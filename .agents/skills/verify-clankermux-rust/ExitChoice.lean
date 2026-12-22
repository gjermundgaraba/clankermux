import OrderActions
import ExitSeal

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication Publication.Trace ExitBatch ExitSchedule V2.ExitOrder
open V2.Publication (publications Numbered)
open V2.Summary (Candidate Observation select finalFields)

namespace ExitChoice

private theorem pick {history previous} (before : List Action) (c : Choice) (after)
    (chosen : rows (before ++ .summary c :: after) =
      select history previous (requests (before ++ .summary c :: after))) :
    Pages.project c.sent = (history (max (latest previous before) c.source.capture)).view false := by
  induction before generalizing previous with
  | nil =>
    simpa [rows, requests, Action.row, Action.request, select, latest] using
      congrArg (·.head?.map Observation.row) chosen
  | cons x xs ih =>
    cases x with
    | event => exact ih chosen
    | page r s =>
      simp only [rows, requests, List.cons_append, List.filterMap_cons, Action.row, Action.request,
        select, List.cons.injEq] at chosen
      exact ih chosen.2
    | summary d =>
      simp only [rows, requests, List.cons_append, List.filterMap_cons, Action.row, Action.request,
        select, List.cons.injEq] at chosen
      exact ih chosen.2

private theorem within {previous cut} (before : List Action) (c : Choice) (after) (early : previous ≤ cut)
    (ready : V2.Summary.Available cut (requests (before ++ .summary c :: after))) :
    max (latest previous before) c.source.capture ≤ c.source.cut := by
  induction before generalizing previous cut with
  | nil =>
    obtain ⟨later, bound, _⟩ := ready
    exact Nat.max_le.mpr ⟨early.trans later, bound⟩
  | cons x xs ih =>
    cases x with
    | event => exact ih early ready
    | page r s => exact ih (Nat.max_le.mpr ⟨early.trans ready.1, ready.2.1⟩) ready.2.2.2
    | summary d => exact ih (Nat.max_le.mpr ⟨early.trans ready.1, ready.2.1⟩) ready.2.2.2

theorem choice {id history finish xs} (ok : Selected id history finish xs) {before c after}
    (here : xs = before ++ .summary c :: after) :
    let i := max (latest 0 before) c.source.capture
    Pages.project c.sent = (history i).view false ∧ i ≤ c.source.cut := by
  subst here
  exact ⟨pick before c after ok.chosen, within before c after (Nat.le_refl 0) ok.ready⟩

inductive Same (id : String) : V2.Publication.Event → V2.Publication.Event → Prop
  | refl (e) : Same id e e
  | created {a b : V2.Session} (old : a.id = id) (new : b.id = id) : Same id (.sessionCreated a) (.sessionCreated b)
  | changed (a b) : Same id (.sessionChanged a) (.sessionChanged b)
  | exited {a b : V2.Session} (old : a.id = id) (new : b.id = id)
      (valid : V2.Publication.Event.valid (.sessionExited a) → V2.Publication.Event.valid (.sessionExited b)) :
      Same id (.sessionExited a) (.sessionExited b)

abbrev Pairs (id : String) := List.Forall₂ (fun p q : V2.ExitOrder.Offer => p.1 = q.1 ∧ Same id p.2 q.2)

private theorem last {id : String} {xs : List V2.ExitOrder.Offer} {x ys} (same : Pairs id (xs ++ [x]) ys) :
    ∃ front e, Pairs id xs front ∧ Same id x.2 e ∧ ys = front ++ [(x.1, e)] := by
  induction xs generalizing ys with
  | nil =>
    cases same with
    | cons h t =>
      cases t
      exact ⟨[], _, .nil, h.2, by rw [h.1]; rfl⟩
  | cons a xs ih =>
    cases same with
    | cons h t =>
      obtain ⟨front, e, init, kind, rfl⟩ := ih t
      exact ⟨_ :: front, e, .cons h init, kind, rfl⟩

theorem substitute {id launched c xs ys} (run : Run id launched c xs) (same : Pairs id xs ys) :
    Run id launched c ys := by
  induction run generalizing ys with
  | initial => cases same; exact .initial
  | created here v s eq =>
    obtain ⟨front, e, init, kind, rfl⟩ := last (xs := []) same
    cases init
    cases kind with
    | refl => exact .created here _ _ eq
    | created _ new => exact .created here _ _ new
  | beginEnd prev live ih => exact (ih same).beginEnd live
  | permit prev check ih => exact (ih same).permit check
  | take prev due free present ih => exact (ih same).take due free present
  | offer prev other visible ih =>
    obtain ⟨front, e, init, kind, rfl⟩ := last same
    refine (ih init).offer ?_ visible
    cases kind with
    | refl => exact other
    | created old | exited old => exact (other old).elim
    | changed => trivial
  | finish prev held v s eq valid ih =>
    obtain ⟨front, e, init, kind, rfl⟩ := last same
    cases kind with
    | refl => exact (ih init).finish held _ _ eq valid
    | exited _ new keep => exact (ih init).finish held _ _ new (keep valid)
  | remove prev won v ih =>
    obtain ⟨front, e, init, kind, rfl⟩ := last same
    cases kind
    exact (ih init).remove won _

theorem valid {id launched c xs} (run : Run id launched c xs) :
    ∀ v s, (v, V2.Publication.Event.sessionExited s) ∈ xs → s.id = id →
      V2.Publication.Event.valid (.sessionExited s) := by
  induction run with
  | initial | created => simp
  | beginEnd _ _ ih | permit _ _ ih | take _ _ _ _ ih => exact ih
  | offer _ other _ ih =>
    intro v s member same
    rcases List.mem_append.mp member with old | new
    · exact ih v s old same
    · cases List.mem_singleton.mp new
      exact (other same).elim
  | finish _ _ _ _ _ proper ih =>
    intro v s member same
    rcases List.mem_append.mp member with old | new
    · exact ih v s old same
    · cases List.mem_singleton.mp new
      exact proper
  | remove _ _ _ ih =>
    intro v s member same
    rcases List.mem_append.mp member with old | new
    · exact ih v s old same
    · simp at new

structure Retained (history : Nat → V2.Session) (finish : Nat) (states : Nat → sealed.Session)
    (xs : List Action) : Prop where
  steps : ∀ i, finish ≤ i → (∃ c ∈ requests xs, i < c.cut) → ExitSeal.Step (states i) (states (i + 1))
  observed : ∀ i, finish ≤ i → (∃ c ∈ requests xs, i ≤ c.cut) →
    finalFields (history i) = ExitSeal.fields (states i)

private theorem sealedAt {history finish states xs c} (kept : Retained history finish states xs)
    (here : c ∈ requests xs) (ended : (history finish).status = .exited) {i} (lower : finish ≤ i) (upper : i ≤ c.cut) :
    finalFields (history i) = finalFields (history finish) := by
  have first := kept.observed finish (Nat.le_refl _) ⟨c, here, lower.trans upper⟩
  have stopped : ExitSeal.status (states finish) ≠ .running := by
    have eq := congrArg (·.2.1) first
    change (history finish).status = ExitSeal.status (states finish) at eq
    rw [← eq, ended]
    decide
  rw [kept.observed i lower ⟨c, here, upper⟩, first]
  exact ExitSeal.history states (fun i lower upper => kept.steps i lower ⟨c, here, upper⟩) stopped i lower upper

theorem exited {id history finish states xs} (ok : Selected id history finish xs)
    (kept : Retained history finish states xs) {before c after} (here : xs = before ++ .summary c :: after)
    (kind : c.kind = .exited) (ended : (Pages.project c.raw).status = .exited) :
    finalFields (Pages.project c.sent) = finalFields (Pages.project c.raw) ∧
      (latest 0 before ≤ finish → Pages.project c.sent = Pages.project c.raw) ∧
      (finish < latest 0 before → Pages.project c.sent = (history (latest 0 before)).view false) := by
  have member : Action.summary c ∈ xs := by simp [here]
  have request : c.source ∈ requests xs := List.mem_filterMap.mpr ⟨_, member, rfl⟩
  have source := ok.source c member
  have at' := ok.exit c member kind
  obtain ⟨value, bound⟩ := choice ok here
  rw [at'] at value source bound
  rw [source] at ended ⊢
  have proof := V2.Summary.exit (history := history) (previous := latest 0 before)
    (fun i lower upper => sealedAt kept request ended lower upper)
    (Nat.le_trans (Nat.le_max_right _ _) bound) (Nat.le_trans (Nat.le_max_left _ _) bound)
  rw [value]
  exact proof

private theorem identity {id history finish xs} (ok : Selected id history finish xs) {c}
    (member : .summary c ∈ xs) : c.raw.id = id ∧ c.sent.id = id := by
  obtain ⟨before, after, here⟩ := List.append_of_mem member
  have source := congrArg V2.Session.id (ok.source c member)
  have value := congrArg V2.Session.id (choice ok here).1
  exact ⟨source.trans (ok.key _), value.trans (ok.key _)⟩

theorem order {id history finish states xs launched expected stage tickets place}
    (ok : Selected id history finish xs) (kept : Retained history finish states xs)
    (schedule : Schedule id launched expected stage tickets place (raw xs)) :
    Run id launched (cut stage tickets place) ((sent xs).map observe) := by
  refine substitute (refine schedule).2 ?_
  suffices ∀ ys, (∀ a ∈ ys, a ∈ xs) → Pairs id ((raw ys).map observe) ((sent ys).map observe) from
    this xs (fun _ h => h)
  intro ys
  induction ys with
  | nil => intro _; exact .nil
  | cons a ys ih =>
    intro all
    have rest := ih (fun x h => all x (List.mem_cons_of_mem _ h))
    have here := all a (by simp)
    cases a with
    | page => exact rest
    | event => exact .cons ⟨rfl, .refl _⟩ rest
    | summary c =>
      obtain ⟨old, new⟩ := identity ok here
      refine .cons ⟨rfl, ?_⟩ rest
      cases kind : c.kind with
      | created =>
        simpa [kind, Kind.event, observe, project] using
          Same.created (id := id) (a := Pages.project c.raw) (b := Pages.project c.sent) old new
      | changed =>
        simpa [kind, Kind.event, observe, project] using
          Same.changed (id := id) (Pages.project c.raw) (Pages.project c.sent)
      | exited =>
        have same : Same id (.sessionExited (Pages.project c.raw)) (.sessionExited (Pages.project c.sent)) := by
          refine .exited old new ?_
          intro proper
          obtain ⟨before, after, split⟩ := List.append_of_mem here
          have eq := (exited ok kept split kind proper.1).1
          have status := congrArg (·.2.1) eq
          have code := congrArg (·.2.2.1) eq
          change (Pages.project c.sent).status = _ at status
          change (Pages.project c.sent).exit = _ at code
          exact ⟨status.trans proper.1, by rw [code]; exact proper.2⟩
        simpa [kind, Kind.event, observe, project] using same

private theorem distinct (e : proto.message.Event) {id m} (other : Other id m e) (n cut)
    (yes : V2.Publication.allow (visible m) (project e) = true) :
    V2.Summary.observe id cut (.event (V2.Refresh.change ⟨n, project e⟩)) = [] := by
  cases e with
  | SessionCreated s =>
    simpa [project, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Pages.project] using
      other s (.inl rfl)
  | SessionExited s =>
    simpa [project, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Pages.project] using
      other s (.inr (.inl rfl))
  | SessionChanged s =>
    simp only [project, V2.Publication.allow, Pages.project] at yes
    simp only [project, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Pages.project,
      List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_singleton]
    rintro _ rfl
    simp only [beq_iff_eq]
    intro same
    exact other s (.inr (.inr ⟨rfl, same ▸ yes⟩)) same
  | _ => simp [project, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation]

theorem observations {id} (xs : List Action) (start : Nat)
    (others : ∀ m e, .event m e ∈ xs → Other id m e) (keys : ∀ c, .summary c ∈ xs → c.sent.id = id) :
    ∃ cut, (V2.Summary.events id cut (publications start ((sent xs).map observe))).Sublist (rows xs) := by
  induction xs generalizing start with
  | nil => exact ⟨fun _ => 0, .slnil⟩
  | cons a xs ih =>
    have next := fun start => ih start (fun m e h => others m e (List.mem_cons_of_mem _ h))
      (fun c h => keys c (List.mem_cons_of_mem _ h))
    cases a with
    | page c s =>
      obtain ⟨cut, same⟩ := next start
      exact ⟨cut, .cons _ same⟩
    | event m e =>
      change ∃ cut, (V2.Summary.events id cut (publications start
        ((visible m, project e) :: (sent xs).map observe))).Sublist (rows xs)
      cases yes : V2.Publication.allow (visible m) (project e) with
      | false =>
        obtain ⟨cut, same⟩ := next start
        exact ⟨cut, by simpa [publications, V2.Publication.offer, yes] using same⟩
      | true =>
        obtain ⟨cut, same⟩ := next (start + 1)
        refine ⟨cut, ?_⟩
        have skip := distinct e (others m e (by simp)) (start + 1) (cut (start + 1)) yes
        simpa [publications, V2.Publication.offer, yes, V2.Summary.events, skip] using same
    | summary c =>
      have key := keys c (by simp)
      change ∃ cut, (V2.Summary.events id cut (publications start ((visible c.map, project (c.kind.event c.sent)) ::
        (sent xs).map observe))).Sublist (⟨c.source.cut, false, Pages.project c.sent⟩ :: rows xs)
      cases yes : V2.Publication.allow (visible c.map) (project (c.kind.event c.sent)) with
      | false =>
        obtain ⟨cut, same⟩ := next start
        exact ⟨cut, .cons _ (by simpa [publications, V2.Publication.offer, yes] using same)⟩
      | true =>
        obtain ⟨cut, same⟩ := next (start + 1)
        let current := fun n => if n = start + 1 then c.source.cut else cut n
        have later : V2.Summary.events id current (publications (start + 1) ((sent xs).map observe)) =
            V2.Summary.events id cut (publications (start + 1) ((sent xs).map observe)) := by
          unfold V2.Summary.events
          refine List.flatMap_congr fun n member => ?_
          have number := List.mem_map_of_mem (f := Numbered.seq) member
          rw [(V2.Publication.ordered _ _).2, List.mem_range'_1] at number
          have no : n.seq ≠ start + 1 := by omega
          simp [current, no]
        have first : V2.Summary.observe id (current (start + 1))
            (.event (V2.Refresh.change ⟨start + 1, project (c.kind.event c.sent)⟩)) =
              [⟨c.source.cut, false, Pages.project c.sent⟩] := by
          cases c.kind <;> simp [Kind.event, project, V2.Summary.observe, V2.Refresh.change,
            V2.Refresh.mutation, current, Pages.project, key]
        refine ⟨current, ?_⟩
        simp only [publications, V2.Publication.offer, yes, ite_true, V2.Summary.events, List.flatMap_cons, first]
        rw [← V2.Summary.events, later]
        exact .cons_cons _ same

theorem follows {id history finish xs} (ok : Selected id history finish xs) (before after : List Action)
    (here : xs = before ++ after) (front : List Observation) (prefixed : front.Sublist (rows before)) (start : Nat) :
    ∃ cut, (front ++ V2.Summary.events id cut (publications start ((sent after).map observe))).Sublist
        (select history 0 (requests xs)) ∧
      V2.Summary.Follows history 0
        (front ++ V2.Summary.events id cut (publications start ((sent after).map observe))) := by
  obtain ⟨cut, tail⟩ := observations after start (id := id)
    (fun m e h => ok.others m e (by simp [here, h])) (fun c h => (identity ok (by simp [here, h])).2)
  have all : (front ++ V2.Summary.events id cut (publications start ((sent after).map observe))).Sublist
      (select history 0 (requests xs)) := by
    rw [← ok.chosen, here, rows, List.filterMap_append]
    exact prefixed.append tail
  exact ⟨cut, all, V2.Summary.restrict (V2.Summary.selected history (Nat.le_refl 0) ok.ready).1 all⟩

private theorem publicationsAppend (xs ys : List V2.ExitOrder.Offer) (start : Nat) :
    publications start (xs ++ ys) = publications start xs ++
      publications (start + (publications start xs).length) ys := by
  induction xs generalizing start with
  | nil => simp [publications]
  | cons p xs ih =>
    obtain ⟨v, e⟩ := p
    cases h : V2.Publication.allow v e <;>
      simp [publications, V2.Publication.offer, h, ih, Nat.add_assoc, Nat.add_comm]

theorem resumed {id history finish xs} (ok : Selected id history finish xs) (before after : List Action)
    (here : xs = before ++ after) (front : List Observation) (prefixed : front.Sublist (rows before))
    (epoch : String) (size : Numbered → Nat) (limit frame at' : Nat) (old later : List Numbered)
    (numbers : old ++ later = publications 0 ((sent xs).map observe)) (past : at' ≤ old.length)
    (applied : (publications 0 ((sent before).map observe)).length ≤ at')
    (retained : V2.Journal.fits size limit frame (old.drop at')) :
    let decision := V2.Journal.subscribe (V2.Journal.cut size limit frame old) epoch false (some at') (some epoch)
    ∃ cut, V2.Summary.Follows history 0
      (front ++ V2.Summary.events id cut (decision.replay old) ++ V2.Summary.events id cut later) := by
  let start := (publications 0 ((sent before).map observe)).length
  obtain ⟨cut, all, _⟩ := follows ok before after here front prefixed (0 + start)
  refine ⟨cut, V2.Summary.continuation history ok.ready id epoch cut front size limit frame at' old later
    past retained (.trans ?_ all)⟩
  refine (List.Sublist.refl front).append ?_
  rw [numbers, here, sent, List.filterMap_append, List.map_append, publicationsAppend]
  change (V2.Summary.events id cut ((publications 0 ((sent before).map observe) ++ _).drop at')).Sublist _
  rw [List.drop_append, List.drop_eq_nil_of_le applied, List.nil_append]
  exact (List.drop_sublist _ _).flatMap _

theorem delivery {id history finish states past now launched expected stage tickets place}
    (select : Selected id history finish (past ++ now)) (kept : Retained history finish states (past ++ now))
    (schedule : Schedule id launched expected stage tickets place (raw (past ++ now)))
    {r : journal.Registry} {frames d s} (state : Journal.Valid r.config.limits frames d s)
    (encode : Encoder) (ws : Journal.Subscribers)
    (start : Nat) (prior : List Receipt) (base : start ≤ frames.length)
    (earlier : prior.map numbered = publications start ((sent past).map observe))
    (written : prior.map (frame encode) = frames.drop start)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : Fits r encode frames.length (sent now)) :
    ∃ receipts t next k,
      run r encode s ws (sent now) = ok (receipts, t, next) ∧
      FanOut encode ws.val receipts next.val ∧
      let all := frames ++ receipts.map (frame encode)
      Journal.Valid r.config.limits all k t ∧
      t.retained.items.map Prod.snd = all.drop k ∧
      (prior ++ receipts).map (frame encode) = all.drop start ∧
      let numbers := (prior ++ receipts).map numbered
      numbers = publications start ((sent (past ++ now)).map observe) ∧
      numbers.map Numbered.seq = List.range' (start + 1) numbers.length ∧
      Contract id launched (numbers.map Numbered.event) ∧
      (∀ v, V2.Publication.Event.sessionExited v ∈ numbers.map Numbered.event → v.id = id →
        ∃ i, finish ≤ i ∧ v = (history i).view false ∧ finalFields v = finalFields (history finish)) ∧
      (∃ cut, V2.Summary.Follows history 0 (V2.Summary.events id cut numbers)) ∧
      ∀ before after, numbers.map Numbered.event = before ++ .sessionRemoved id :: after →
        ∀ v : V2.Refresh.View,
          ((.sessionRemoved id :: after : List V2.Publication.Event).foldl
            (fun w e => V2.Refresh.apply w (V2.Refresh.mutation e)) v) id = none := by
  obtain ⟨rs, t, next, k, call, numbers, same, fan, valid', _, retained⟩ :=
    segment state encode ws (sent past) (sent now) start prior base earlier written cap slots room
  have join : sent past ++ sent now = sent (past ++ now) := by simp [sent]
  rw [join] at numbers
  refine ⟨rs, t, next, k, call, fan, valid', retained, same, numbers, ?_⟩
  rw [numbers]
  have ran := order select kept schedule
  obtain ⟨seq, safe⟩ := V2.ExitOrder.order ran start
  obtain ⟨cut, _, safeRows⟩ := follows select [] _ rfl [] .slnil start
  refine ⟨seq, safe, ?_, ⟨cut, safeRows⟩, fun _ _ eq => absent safe eq⟩
  intro v member key
  rw [(V2.Publication.ordered start _).1] at member
  obtain ⟨⟨w, e⟩, member, eq⟩ := List.mem_map.mp member
  change e = _ at eq
  subst e
  obtain ⟨⟨m, e⟩, inside, eq⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  obtain ⟨a, listed, made⟩ := List.mem_filterMap.mp inside
  have shape : project e = .sessionExited v := congrArg Prod.snd eq
  cases a with
  | page => simp [Action.sent] at made
  | event =>
    simp only [Action.sent, Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    have other := select.others _ _ listed
    rename_i e
    cases e <;> simp [project] at shape
    subst v
    exact (other _ (.inr (.inl rfl)) key).elim
  | summary c =>
    simp only [Action.sent, Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨_, rfl⟩ := made
    cases kind : c.kind <;> simp [kind, Kind.event, project] at shape
    subst v
    obtain ⟨before, after, split⟩ := List.append_of_mem listed
    have rawListed : (visible c.map, V2.Publication.Event.sessionExited (Pages.project c.raw)) ∈
        (raw (past ++ now)).map observe := by
      refine List.mem_map.mpr ⟨(c.map, .SessionExited c.raw), List.mem_filterMap.mpr ⟨_, listed, ?_⟩, rfl⟩
      simp [Action.raw, kind, Kind.event]
    have proper := valid (refine schedule).2 _ _ rawListed (identity select listed).1
    obtain ⟨final, _, _⟩ := exited select kept split kind proper.1
    have value := (choice select split).1
    have at' := select.exit c listed kind
    refine ⟨_, at' ▸ Nat.le_max_right _ _, value, final.trans ?_⟩
    rw [select.source c listed, at']
    rfl

theorem ended {id history finish states xs} (ok : Selected id history finish xs)
    (kept : Retained history finish states xs) {before c after} (here : xs = before ++ .summary c :: after)
    (kind : c.kind = .exited) {s : lifecycle.Session} {e stamp bytes markers}
    (payload : ExitSnapshot.Payload s e stamp bytes markers c.raw) :
    finalFields (Pages.project c.sent) =
      (s.id, .exited, some (Life.exit e), some stamp, (Life.terminal s).onExit, ⟨bytes, markers⟩) := by
  have stopped : (Pages.project c.raw).status = .exited := by
    change Pages.status c.raw.status = _
    rw [payload.status]
    rfl
  exact (exited ok kept here kind stopped).1.trans (ExitSeal.captured payload)

theorem released {id history finish states xs launched expected stage tickets}
    (select : Selected id history finish xs) (kept : Retained history finish states xs)
    (schedule : Schedule id launched expected stage tickets .listed (raw xs))
    {gate : Key} (admitted : gate ∈ tickets) {winner lock busy edges events}
    (call : empty.withdraw id gate winner lock busy = ok (edges, events))
    (mutex : Exclusion stage edges) (start : Nat) :
    Prior id launched ((publications start ((sent xs).map observe)).map Numbered.event) :=
  beforeTake (order select kept schedule) (by simp [cut, List.ne_nil_of_mem admitted])
    (exclusion (refine schedule).1 admitted call mutex) start

end ExitChoice

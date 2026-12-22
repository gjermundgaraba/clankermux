import V2.RefreshReplay
import V2.ExitOrder

namespace V2.Summary

structure Observation where
  cut : Nat
  page : Bool
  row : Session
  deriving DecidableEq, Repr

def observe (id : String) (cut : Nat) (step : Refresh.Step) : List Observation :=
  let (page, rows) := match step with
    | .subscribe r => (true, r.sessions.getD [])
    | .list r => (true, r.sessions)
    | .event e => (false, match e.mutation with | .upsert s => [s] | _ => [])
  (rows.filter (·.id == id)).map (⟨cut, page, ·⟩)

def events (id : String) (cut : Nat → Nat) (xs : List Publication.Numbered) :=
  xs.flatMap fun n => observe id (cut n.seq) (.event (Refresh.change n))

def Follows (history : Nat → Session) : Nat → List Observation → Prop
  | _, [] => True
  | start, x :: xs => ∃ i, start ≤ i ∧ i ≤ x.cut ∧ (x.page → i = x.cut) ∧
      x.row = (history i).view false ∧ Follows history i xs

theorem restrict {history start xs ys} (ordered : Follows history start xs)
    (kept : List.Sublist ys xs) : Follows history start ys := by
  suffices ∀ k, k ≤ start → Follows history k ys from this start (Nat.le_refl _)
  induction kept generalizing start with
  | slnil => intro _ _; trivial
  | cons _ _ ih =>
    obtain ⟨i, le, _, _, _, tail⟩ := ordered
    exact fun k lower => ih tail k (Nat.le_trans lower le)
  | cons_cons _ _ ih =>
    obtain ⟨i, le, bound, exactPage, value, tail⟩ := ordered
    exact fun _ lower => ⟨i, Nat.le_trans lower le, bound, exactPage, value, ih tail i (Nat.le_refl _)⟩

theorem changed {history start x y xs} (ordered : Follows history start (x :: y :: xs))
    {α : Type} (field : Session → α) (different : field x.row ≠ field y.row) :
    ∃ i j, start ≤ i ∧ i ≤ x.cut ∧ i < j ∧ j ≤ y.cut ∧
      x.row = (history i).view false ∧ y.row = (history j).view false := by
  obtain ⟨i, lo, hi, _, a, j, le, endBound, _, b, _⟩ := ordered
  exact ⟨i, j, lo, hi, Nat.lt_of_le_of_ne le (fun eq => different (by rw [a, b, eq])),
    endBound, a, b⟩

structure Candidate where
  cut : Nat
  capture : Nat
  page : Bool
  deriving DecidableEq, Repr

def Available : Nat → List Candidate → Prop
  | _, [] => True
  | previous, x :: xs => previous ≤ x.cut ∧ x.capture ≤ x.cut ∧
      (x.page → x.capture = x.cut) ∧ Available x.cut xs

def select (history : Nat → Session) : Nat → List Candidate → List Observation
  | _, [] => []
  | previous, x :: xs =>
    let i := max previous x.capture
    ⟨x.cut, x.page, (history i).view false⟩ :: select history i xs

theorem selected {previous cut xs} (history : Nat → Session) (before : previous ≤ cut)
    (available : Available cut xs) :
    Follows history previous (select history previous xs) ∧
      (select history previous xs).map Observation.cut = xs.map Candidate.cut := by
  induction xs generalizing previous cut with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    obtain ⟨later, bound, page, tail⟩ := available
    have prior := Nat.le_trans before later
    have fits := Nat.max_le.mpr ⟨prior, bound⟩
    obtain ⟨safe, same⟩ := ih fits tail
    refine ⟨⟨_, Nat.le_max_left _ _, fits, fun h => ?_, rfl, safe⟩, ?_⟩
    · rw [page h, Nat.max_eq_right prior]
    · simp [select, same]

theorem resume (id epoch : String) (cut : Nat → Nat) (before : List Observation)
    (size : Publication.Numbered → Nat) (limit frame after : Nat)
    (xs later : List Publication.Numbered) (past : after ≤ xs.length)
    (retained : Journal.fits size limit frame (xs.drop after)) :
    let decision := Journal.subscribe (Journal.cut size limit frame xs) epoch false (some after) (some epoch)
    before ++ events id cut (decision.replay xs) ++ events id cut later =
      before ++ events id cut ((xs ++ later).drop after) := by
  intro decision
  rw [← Journal.replayBeforeLive size limit frame xs later epoch after past retained]
  simp [events, decision]

theorem continuation (history : Nat → Session) {requests : List Candidate}
    (available : Available 0 requests) (id epoch : String) (cut : Nat → Nat)
    (before : List Observation) (size : Publication.Numbered → Nat) (limit frame after : Nat)
    (xs later : List Publication.Numbered) (past : after ≤ xs.length)
    (retained : Journal.fits size limit frame (xs.drop after))
    (admitted : (before ++ events id cut ((xs ++ later).drop after)).Sublist
      (select history 0 requests)) :
    let decision := Journal.subscribe (Journal.cut size limit frame xs) epoch false (some after) (some epoch)
    Follows history 0 (before ++ events id cut (decision.replay xs) ++ events id cut later) := by
  dsimp only
  rw [resume id epoch cut before size limit frame after xs later past retained]
  exact restrict (selected history (Nat.le_refl _) available).1 admitted

theorem removal {id launched c xs} (run : ExitOrder.Run id launched c xs)
    {before after} (removed : (Publication.publications 0 xs).map Publication.Numbered.event =
      before ++ .sessionRemoved id :: after) (v : Refresh.View) :
    ExitOrder.Prior id launched before ∧
    ((.sessionRemoved id :: after : List Publication.Event).foldl
      (fun w e => Refresh.apply w (Refresh.mutation e)) v) id = none := by
  have ok := (ExitOrder.order run 0).2
  exact ⟨(ok before after removed).1, ExitOrder.absent ok removed v⟩

def finalFields (s : Session) :=
  (s.id, s.status, s.exit, s.exitedAt, s.onExit, s.cursor)

theorem exit {history : Nat → Session} {finish previous cut : Nat}
    (sealed : ∀ i, finish ≤ i → i ≤ cut → finalFields (history i) = finalFields (history finish))
    (present : finish ≤ cut) (earlier : previous ≤ cut) :
    let sent := (history (max previous finish)).view false
    finalFields sent = finalFields (history finish) ∧
      (previous ≤ finish → sent = (history finish).view false) ∧
      (finish < previous → sent = (history previous).view false) := by
  refine ⟨sealed _ (Nat.le_max_right _ _) (Nat.max_le.mpr ⟨earlier, present⟩), ?_, ?_⟩
  · intro le
    rw [Nat.max_eq_right le]
  · intro lt
    rw [Nat.max_eq_left (Nat.le_of_lt lt)]

theorem afterPage {history start p x xs}
    (ordered : Follows history start (p :: x :: xs)) (page : p.page) :
    p.row = (history p.cut).view false ∧
    ∃ j, p.cut ≤ j ∧ j ≤ x.cut ∧ x.row = (history j).view false := by
  obtain ⟨i, _, _, current, a, j, le, bound, _, b, _⟩ := ordered
  have eq := current page
  subst i
  exact ⟨a, j, le, bound, b⟩

theorem reversion {history start a b c xs}
    (ordered : Follows history start (a :: b :: c :: xs))
    {α : Type} (field : Session → α) (change : field a.row ≠ field b.row)
    (back : field c.row = field a.row) :
    ∃ i j k, i < j ∧ j < k ∧ k ≤ c.cut ∧ field ((history i).view false) = field a.row ∧
      field ((history j).view false) = field b.row ∧ field ((history k).view false) = field a.row := by
  obtain ⟨i, _, _, _, aa, j, first, _, _, bb, k, second, bound, _, cc, _⟩ := ordered
  refine ⟨i, j, k, Nat.lt_of_le_of_ne first ?_, Nat.lt_of_le_of_ne second ?_, bound, ?_, ?_, ?_⟩
  · exact fun eq => change (by rw [aa, bb, eq])
  · exact fun eq => change (by rw [← back, cc, bb, eq])
  · rw [aa]
  · rw [bb]
  · rw [← cc, back]

namespace Example

private def row (label : String) : Session :=
  ⟨"t", label, .running, ["/bin/cat"], "/home", some 20, 80, 24, "", "", .keep,
    "2026-12-21T00:00:00Z", none, none, ⟨0, 0⟩, [], none, none, none, ⟨.latest, none⟩⟩

private def edit (i : Nat) := row (if i = 0 then "" else "new")

private def page : Refresh.Step := .subscribe ⟨"epoch", 1, some [edit 1], none, false⟩

private def changes (xs : List Publication.Event) :=
  events "t" (fun _ => 1) (Publication.publications 1 (xs.map (fun e => (fun _ => true, e))))

theorem overlap :
    let a := edit 0
    let b := edit 1
    select edit 0 [⟨1, 0, false⟩, ⟨1, 1, false⟩] =
      changes [.sessionChanged a, .sessionChanged b] ∧
    select edit 0 [⟨1, 1, false⟩, ⟨1, 0, false⟩] =
      changes [.sessionChanged b, .sessionChanged b] ∧
    Follows edit 0 (observe "t" 1 page ++ changes [.sessionChanged b]) ∧
    ¬ Follows edit 0 (observe "t" 1 page ++ changes [.sessionCreated a]) := by
  refine ⟨rfl, rfl, ⟨1, by decide, by decide, fun _ => rfl, rfl,
    1, by decide, by decide, by simp, rfl, trivial⟩, ?_⟩
  change ¬ Follows edit 0 [⟨1, true, edit 1⟩, ⟨1, false, edit 0⟩]
  rintro ⟨i, _, _, pageAt, _, j, le, bound, _, value, _⟩
  have one : i = 1 := pageAt rfl
  have : j = 1 := Nat.le_antisymm bound (one ▸ le)
  subst j
  exact (by decide : (edit 0).label ≠ ((edit 1).view false).label) (congrArg Session.label value)

theorem pageOnly :
    let both : List Publication.Numbered :=
      [⟨1, .sessionCreated (edit 0)⟩, ⟨2, .sessionChanged (edit 0)⟩, ⟨3, .sessionChanged (edit 1)⟩]
    let decision := Journal.subscribe (Journal.cut (fun _ => 1) 2 10 both) "epoch" false
      (some 1) (some "epoch")
    let rows := events "t" (fun _ => 1) (decision.replay both)
    decision = .resume 1 ∧ Follows edit 0 rows ∧
      ¬ Follows edit 0 (observe "t" 1 page ++ rows) := by
  refine ⟨rfl, ⟨0, by decide, by decide, by simp, rfl, 1, by decide, by decide,
    by simp, rfl, trivial⟩, ?_⟩
  change ¬ Follows edit 0 [⟨1, true, edit 1⟩, ⟨1, false, edit 0⟩, ⟨1, false, edit 1⟩]
  intro h
  have old : Follows edit 0 [⟨1, true, edit 1⟩, ⟨1, false, edit 0⟩] :=
    restrict h (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))
  exact overlap.2.2.2 old

theorem laterEdit :
    let history := fun n => if n = 2 then edit 0 else edit n
    let requests : List Candidate := [⟨0, 0, false⟩, ⟨1, 1, true⟩, ⟨1, 0, false⟩, ⟨2, 2, false⟩]
    Follows history 0 (select history 0 requests) ∧
      (select history 0 requests).map (fun x => x.row.label) = ["", "new", "new", ""] := by
  intro history requests
  exact ⟨(selected history (Nat.le_refl 0) (xs := requests)
    (by simp [requests, Available])).1, rfl⟩

theorem stale :
    ¬ Follows edit 0 (changes [.sessionChanged (edit 1), .sessionChanged (edit 0)]) := by
  change ¬ Follows edit 0 [⟨1, false, edit 1⟩, ⟨1, false, edit 0⟩]
  rintro ⟨i, _, _, _, first, j, le, hi, _, second, _⟩
  have pos : i ≠ 0 := by
    rintro rfl
    exact (by decide : (edit 1).label ≠ ((edit 0).view false).label) (congrArg Session.label first)
  change j ≤ 1 at hi
  have : j = 1 := by omega
  subst j
  exact (by decide : (edit 0).label ≠ ((edit 1).view false).label) (congrArg Session.label second)

private def done (label : String) : Session :=
  { row label with
    pid := none, status := .exited, exit := some (.code 0)
    exitedAt := some "2026-12-21T00:00:01Z", cursor := ⟨0, 1⟩ }

theorem endRows :
    let history := fun i => match i with | 0 => row "" | 1 => done "" | _ => done "new"
    let quiet : List Candidate := [⟨1, 0, false⟩, ⟨1, 1, false⟩]
    let overtaken : List Candidate := [⟨2, 2, true⟩, ⟨2, 1, false⟩]
    let later := events "t" (fun _ => 2) [⟨3, .sessionExited (done "new")⟩]
    select history 0 quiet = changes [.sessionChanged (row ""), .sessionExited (done "")] ∧
    select history 0 overtaken = observe "t" 2 (.list ⟨none, [done "new"], none, 2⟩) ++ later ∧
    Follows history 0 (select history 0 quiet) ∧ Follows history 0 (select history 0 overtaken) := by
  intro history quiet overtaken later
  exact ⟨rfl, rfl, (selected history (Nat.le_refl 0) (xs := quiet)
    (by simp [quiet, Available])).1, (selected history (Nat.le_refl 0) (xs := overtaken)
    (by simp [overtaken, Available])).1⟩

theorem loaded :
    let restored := {row "" with status := .restored, pid := none}
    let history := fun _ : Nat => restored
    let gone := events "t" (fun _ => 0) [⟨1, .sessionRemoved "t"⟩]
    let fresh := observe "t" 0 (.list ⟨none, [restored], none, 0⟩)
    let answer := Journal.subscribe ⟨1, 1⟩ "new" false (some 1) (some "old")
    answer = .gap ∧ answer.replay ([⟨1, .sessionCreated (edit 1)⟩] : List Publication.Numbered) = [] ∧
      gone = [] ∧ Follows history 0 (fresh ++ gone) := by
  exact ⟨rfl, rfl, rfl, 0, by decide, by decide, fun _ => rfl, rfl, trivial⟩

end Example

end V2.Summary

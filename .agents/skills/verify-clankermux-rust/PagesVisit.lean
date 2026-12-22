import Pages
import Visit.Funs

open Aeneas Aeneas.Std Result
open entry.pages (Registry Session)
namespace Pages.Visit

abbrev Entry := visit.runner.VisitEntry
abbrev Table := List (String × Entry)
abbrev Terminals := visit.Terminals

def slot : Entry → Option order.Slot
  | .Standalone s => some s
  | .Command s => s

def put (s : order.Slot) : Entry → Entry
  | .Standalone _ => .Standalone s
  | .Command _ => .Command (some s)

def shown (t : Terminals) : Entry → entry.pages.runner.Entry
  | .Standalone s => .Standalone (t s.shared).1
  | .Command s => .Command (s.map fun s => (t s.shared).1)

def observed (s : order.Slot) (issued : Std.U64) (row : Item) : order.Slot :=
  if s.published < issued then { s with floor := some (issued, row) } else s

theorem observe (s : order.Slot) (issued : Std.U64) (row : Item) :
    order.Slot.observe s issued row = ok (observed s issued row) := by
  unfold order.Slot.observe observed
  split <;> simp_all [order.proto.message.Session.Insts.CoreCloneClone.clone, sessionCopy]

theorem slotMut (e : Entry) :
    ∃ back, e.slot_mut = ok (slot e, back) ∧ back (slot e) = e ∧
      ∀ s, (slot e).isSome → back (some s) = put s e := by
  rcases e with s | (_ | s) <;>
    simp [visit.runner.VisitEntry.slot_mut, visit.core.option.Option.as_mut, slot, put]

theorem absent (e : Entry) (none : slot e = none) (t codec count budget sent) :
    visit.visit e t codec count budget sent = ok ((sent, false), e) := by
  obtain ⟨back, call, same, _⟩ := slotMut e
  rw [none] at call same
  simp [visit.visit, call, same]

abbrev Buffer := visit.Page

private theorem next (x : Session) (xs : List Session) (cap : (x :: xs).length ≤ Std.Usize.max) :
    ∃ rest, alloc.vec.into_iter.IteratorIntoIter.next (iterator (x :: xs) cap) =
      ok (some x, iterator xs rest) := by
  refine ⟨(Nat.le_succ _).trans cap, ?_⟩
  unfold iterator alloc.vec.into_iter.IteratorIntoIter.next
  split <;> rename_i e <;> simp at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

private theorem finished (cap : ([] : List Session).length ≤ Std.Usize.max) :
    ∃ rest, alloc.vec.into_iter.IteratorIntoIter.next (iterator [] cap) = ok (none, iterator [] rest) := by
  refine ⟨cap, ?_⟩
  unfold iterator alloc.vec.into_iter.IteratorIntoIter.next
  split <;> rename_i e <;> simp at e
  rfl

abbrev Turn := ControlFlow (Input × Output × Bytes × Std.Usize) (Output × Bool)

def Agrees (e : Entry) (s : order.Slot) (t : Terminals) (xs : List Session)
    (sent : Output) (more : Bool) (result : Result ((visit.Page × Bool) × Entry)) : Turn → Prop
  | .done (out, stopped) => out = sent ∧ stopped = true ∧
      ∃ encoded bytes, result = ok ((⟨sent, encoded, bytes, true⟩, true), e)
  | .cont (rest, out, encoded, bytes) => ∃ row cap,
      (t s.shared).1.to_proto false = ok row ∧ out.val = sent.val ++ [row] ∧
      rest = iterator xs cap ∧
      result = ok ((⟨out, encoded, bytes, more⟩, false), put (observed s (t s.shared).2 row) e)

private theorem append {xs out : Output} {x : Item} (h : xs.push x = ok out) :
    out.val = xs.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [ok.injEq] at h
    subst out
    simp
  · simp at h

theorem step (e : Entry) (s : order.Slot) (present : slot e = some s) (t : Terminals) (codec : Codec)
    (count budget : Std.Usize) (xs : List Session) (cap : ((t s.shared).1 :: xs).length ≤ Std.Usize.max)
    (sent : Output) (encoded : Bytes) (bytes : Std.Usize) (more : Bool) {r}
    (run : Registry.page_of_loop.body codec count budget (iterator ((t s.shared).1 :: xs) cap)
      sent encoded bytes = ok r) :
    Agrees e s t xs sent more (visit.visit e t codec count budget ⟨sent, encoded, bytes, more⟩) r := by
  obtain ⟨back, call, same, wrote⟩ := slotMut e
  rw [present] at call same
  have saved := fun next => wrote next (by simp [present])
  obtain ⟨rest, advance⟩ := next (t s.shared).1 xs cap
  unfold Registry.page_of_loop.body at run
  unfold visit.visit
  rw [advance, bind_ok] at run
  rw [call, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  by_cases full : sent.len = count
  · simp only [full, ite_true, ok.injEq] at run
    subst r
    exact ⟨rfl, rfl, encoded, bytes, by simp [full, same]⟩
  simp only [full, ite_false, entry.pages.Guard.lock, bind_ok, core.option.Option.unwrap, ofOption] at run
  simp only [full, ite_false, visit.Slot.lock, bind_ok, core.option.Option.unwrap, ofOption,
    visit.Locked.to_proto, visit.serde_json.to_writer, visit.Slot.observe, observe]
  obtain ⟨row, taken, run⟩ := success.mp run
  obtain ⟨clean, cleared, run⟩ := success.mp run
  obtain ⟨⟨written, buffer⟩, encoding, run⟩ := success.mp run
  obtain ⟨_, expected, run⟩ := success.mp run
  obtain ⟨length, counted, run⟩ := success.mp run
  obtain ⟨total, charged, run⟩ := success.mp run
  obtain ⟨empty, tested, run⟩ := success.mp run
  simp only [taken, cleared, encoding, expected, counted, charged, tested, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases empty with
  | true =>
    obtain ⟨out, pushed, run⟩ := success.mp run
    simp only [ok.injEq] at run
    subst r
    refine ⟨row, rest, taken, ?_, rfl, ?_⟩
    · exact append pushed
    · simp only [pushed, bind_ok, saved, ite_true]
  | false =>
    by_cases over : total > budget
    · simp only [Bool.false_eq_true, over, ite_true, ite_false, ok.injEq] at run ⊢
      subst r
      exact ⟨rfl, rfl, buffer, total, by rw [same]⟩
    · simp only [Bool.false_eq_true, over, ite_false] at run ⊢
      obtain ⟨out, pushed, run⟩ := success.mp run
      simp only [ok.injEq] at run
      subst r
      refine ⟨row, rest, taken, ?_, rfl, ?_⟩
      · exact append pushed
      · simp only [pushed, bind_ok, saved]

def walk (t : Terminals) (codec : Codec) (count budget : Std.Usize) :
    Table → visit.Page → Result (visit.Page × Table)
  | [], page => ok (page, [])
  | (id, e) :: rest, page =>
    visit.visit e t codec count budget page >>= fun turn =>
      if turn.1.2 then ok (turn.1.1, (id, turn.2) :: rest)
      else walk t codec count budget rest turn.1.1 >>= fun later =>
        ok (later.1, (id, turn.2) :: later.2)

def traverse (t : Terminals) (codec : Codec) (count budget : Std.Usize) (after : Option String) :
    Table → visit.Page → Result (visit.Page × Table)
  | [], page => ok (page, [])
  | (id, e) :: rest, page =>
    if V2.Pages.later after id then walk t codec count budget ((id, e) :: rest) page
    else traverse t codec count budget after rest page >>= fun later =>
      ok (later.1, (id, e) :: later.2)

def handles (t : Terminals) (rs : Table) : List Session :=
  rs.filterMap fun r => (slot r.2).map fun s => (t s.shared).1

inductive Written (t : Terminals) : Table → Table → List Item → Prop
  | untouched (rs) : Written t rs rs []
  | skip {id e rs rs' rows} : slot e = none → Written t rs rs' rows →
      Written t ((id, e) :: rs) ((id, e) :: rs') rows
  | select {id e s row rs rs' rows} : slot e = some s →
      (t s.shared).1.to_proto false = ok row → Written t rs rs' rows →
      Written t ((id, e) :: rs) ((id, put (observed s (t s.shared).2 row) e) :: rs') (row :: rows)

theorem agree (t : Terminals) (codec : Codec) (count budget : Std.Usize) (rs : Table)
    (cap : (handles t rs).length ≤ Std.Usize.max) (sent : Output) (encoded : Bytes)
    (bytes : Std.Usize) {out more}
    (run : Registry.page_of_loop (iterator (handles t rs) cap) codec count budget sent encoded bytes =
      ok (out, more)) :
    ∃ b u rs' rows,
      walk t codec count budget rs ⟨sent, encoded, bytes, false⟩ = ok (⟨out, b, u, more⟩, rs') ∧
      out.val = sent.val ++ rows ∧ Written t rs rs' rows := by
  induction rs generalizing sent encoded bytes with
  | nil =>
    unfold Registry.page_of_loop at run
    rw [loop.eq_1] at run
    obtain ⟨rest, advance⟩ := finished cap
    simp only [Registry.page_of_loop.body, handles, List.filterMap_nil, advance, bind_ok,
      Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨encoded, bytes, [], [], rfl, by simp, .untouched []⟩
  | cons r rs ih =>
    obtain ⟨id, e⟩ := r
    cases present : slot e with
    | none =>
      have hs : handles t ((id, e) :: rs) = handles t rs := by simp [handles, present]
      simp only [hs] at run cap
      obtain ⟨b, u, rs', rows, walked, split, written⟩ := ih cap sent encoded bytes run
      exact ⟨b, u, (id, e) :: rs', rows, by simp [walk, absent e present, walked], split, .skip present written⟩
    | some s =>
      have hs : handles t ((id, e) :: rs) = (t s.shared).1 :: handles t rs := by simp [handles, present]
      simp only [hs] at run cap
      unfold Registry.page_of_loop at run
      rw [loop.eq_1] at run
      obtain ⟨turn, once, run⟩ := success.mp run
      have visited := step e s present t codec count budget _ cap sent encoded bytes false once
      rcases turn with ⟨rest, more', b, u⟩ | ⟨last, stopped⟩
      · obtain ⟨row, cap', taken, grown, rfl, call⟩ := visited
        obtain ⟨b', u', rs', rows, walked, split, written⟩ := ih cap' more' b u run
        exact ⟨b', u', _, row :: rows, by simp [walk, call, walked], by simp [split, grown],
          .select present taken written⟩
      · obtain ⟨rfl, rfl, b, u, call⟩ := visited
        simp at run
        obtain ⟨rfl, rfl⟩ := run
        exact ⟨b, u, (id, e) :: rs, [], by simp [walk, call], by simp, .untouched _⟩

def Selected (t : Terminals) (before after : String × Entry) : Prop :=
  match slot before.2 with
  | none => after = before
  | some s => ∃ row, (t s.shared).1.to_proto false = ok row ∧
      after = (before.1, put (observed s (t s.shared).2 row) before.2)

theorem written {t rs rs' rows} (h : Written t rs rs' rows) (valid : ∀ s ∈ handles t rs, Valid s) :
    ∃ chosen updated rest, rs = chosen ++ rest ∧ rs' = updated ++ rest ∧
      List.Forall₂ (Selected t) chosen updated ∧
      rows.map project = (handles t chosen).map listed := by
  induction h with
  | untouched rs => exact ⟨[], [], rs, rfl, rfl, .nil, rfl⟩
  | @skip id e rs rs' rows absent _ ih =>
    obtain ⟨xs, ys, rest, rfl, rfl, each, view⟩ := ih (by simpa [handles, absent] using valid)
    exact ⟨(id, e) :: xs, (id, e) :: ys, rest, rfl, rfl,
      .cons (by simp [Selected, absent]) each, by simpa [handles, absent] using view⟩
  | @select id e s row rs rs' rows present taken _ ih =>
    have all : ∀ x ∈ (t s.shared).1 :: handles t rs, Valid x := by simpa [handles, present] using valid
    obtain ⟨xs, ys, rest, rfl, rfl, each, view⟩ := ih (fun x h => all x (.tail _ h))
    obtain ⟨item, call, fields⟩ := session _ (all _ (.head _)) false
    obtain rfl : row = item := by simpa [taken] using call
    exact ⟨(id, e) :: xs, _ :: ys, rest, rfl, rfl,
      .cons (by simp only [Selected, present]; exact ⟨row, taken, rfl⟩) each,
      by simpa [handles, present, listed] using And.intro fields view⟩

theorem range (t : Terminals) (codec : Codec) (count budget : Std.Usize) (after : Option String)
    (rs : Table) (order : rs.Pairwise fun x y => x.1 < y.1) (sent : visit.Page) :
    ∃ before, rs = before ++ rs.filter (fun r => V2.Pages.later after r.1) ∧
      (∀ r ∈ before, V2.Pages.later after r.1 = false) ∧
      traverse t codec count budget after rs sent =
        (walk t codec count budget (rs.filter fun r => V2.Pages.later after r.1) sent >>= fun later =>
          ok (later.1, before ++ later.2)) := by
  induction rs with
  | nil => exact ⟨[], rfl, by simp, by simp [traverse, walk]⟩
  | cons r rs ih =>
    obtain ⟨id, e⟩ := r
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    by_cases later : V2.Pages.later after id
    · have all : ((id, e) :: rs).filter (fun r => V2.Pages.later after r.1) = (id, e) :: rs := by
        apply List.filter_eq_self.mpr
        intro r member
        rcases List.mem_cons.mp member with rfl | member
        · exact later
        cases after with
        | none => rfl
        | some key => exact decide_eq_true (Std.lt_trans (of_decide_eq_true later : key < id) (first r member))
      refine ⟨[], all.symm, by simp, ?_⟩
      rw [all]
      simp only [traverse, later, ite_true, List.nil_append]
      exact (bind_pure _).symm
    · obtain ⟨before, split, early, run⟩ := ih order
      refine ⟨(id, e) :: before, ?_, ?_, ?_⟩
      · simp only [List.filter_cons, later, List.cons_append]
        exact congrArg _ split
      · intro r member
        rcases List.mem_cons.mp member with rfl | member
        · simpa using later
        · exact early r member
      · simp only [traverse, later, List.filter_cons, run]
        simp

def erased (t : Terminals) (rs : Table) : List Row := rs.map fun r => (r.1, shown t r.2)

theorem sameHandles (t : Terminals) (rs : Table) : visible (erased t rs) = handles t rs := by
  simp only [visible, erased, handles, List.filterMap_map]
  congr 1
  funext r
  rcases r with ⟨_, _ | (_ | _)⟩ <;> rfl

theorem page {size r after} (ready : Ready size r after) (t : Terminals) (rs : Table)
    (same : r.state.sessions.val = erased t rs) (order : rs.Pairwise fun x y => x.1 < y.1) :
    ∃ count budget out b u more before chosen updated rest,
      entry.proto.limits.cap r.config.limits.page = ok count ∧
      budget.val = min r.config.limits.max_frame.val Std.Usize.max - 4096 ∧
      traverse t r.codec count budget after rs ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, false⟩ =
        ok (⟨out, b, u, more⟩, before ++ updated ++ rest) ∧
      rs = before ++ chosen ++ rest ∧ (∀ r ∈ before, V2.Pages.later after r.1 = false) ∧
      Written t (chosen ++ rest) (updated ++ rest) out.val ∧
      List.Forall₂ (Selected t) chosen updated ∧
      out.val.map project = (handles t chosen).map listed ∧
      V2.Pages.finish (out.val.map project) more = model size r after ∧
      Registry.page_of r r.state after =
        ok ⟨out, (V2.Pages.finish (out.val.map project) more).next⟩ := by
  obtain ⟨p, called, view⟩ := pageOf ready
  obtain ⟨limit, limited, _⟩ := markerCap r.config.limits.max_frame
  obtain ⟨count, counted, _⟩ := markerCap r.config.limits.page
  let budget := core.num.Usize.saturating_sub limit entry.pages.PAGE_MARGIN
  have hbudget : budget.val = min r.config.limits.max_frame.val Std.Usize.max - 4096 := by
    simp [budget, entry.pages.PAGE_MARGIN, core.num.Usize.saturating_sub, satVal, *]
  obtain ⟨cap, picked⟩ := selection r.state after
  have eligibleRows : visible (eligible r.state after) =
      handles t (rs.filter fun r => V2.Pages.later after r.1) := by
    rw [← sameHandles, eligible, same]
    simp [erased, List.filter_map, Function.comp_def]
  have run := called
  simp only [Registry.page_of, limited, counted, lift, bind_ok] at run
  obtain ⟨low, bound, run⟩ := success.mp run
  obtain ⟨span, ranged, run⟩ := success.mp run
  obtain ⟨xs, mapped, run⟩ := success.mp run
  obtain ⟨iter, started, run⟩ := success.mp run
  simp only [bound, ranged, mapped, started, bind_ok, ok.injEq] at picked
  subst iter
  obtain ⟨⟨out, more⟩, looped, run⟩ := success.mp run
  have closed := (finish out more).symm.trans run
  simp only [ok.injEq] at closed
  simp only [eligibleRows] at cap looped
  obtain ⟨b, u, updated, rows, walked, split, wrote⟩ := agree t _ _ _ _ cap _ _ _ looped
  obtain ⟨before, parts, early, traversed⟩ := range t r.codec count budget after rs order
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, false⟩
  have valid : ∀ x ∈ handles t (rs.filter fun r => V2.Pages.later after r.1), Valid x := by
    intro x member
    apply ready.valid
    rw [← eligibleRows] at member
    obtain ⟨row, found, shown⟩ := List.mem_filterMap.mp member
    exact List.mem_filterMap.mpr ⟨row, (List.mem_filter.mp found).1, shown⟩
  obtain ⟨chosen, changed, rest, old, new, each, fields⟩ := written wrote valid
  have emitted : out.val = rows := by simpa using split
  refine ⟨count, budget, out, b, u, more, before, chosen, changed, rest, counted, hbudget,
    ?_, ?_, early, by rw [emitted, ← old, ← new]; exact wrote, each, by rw [emitted]; exact fields, ?_, ?_⟩
  · rw [traversed, walked, new]
    simp
  · rw [List.append_assoc, ← old]
    exact parts
  · rw [← view, ← closed]
    rfl
  · rw [called, ← closed]

def Returned (t : Terminals) (rs rs' : Table) (rows : List Item) (id : String) : Prop :=
  (rs'.lookup id = rs.lookup id ∧ ∀ p ∈ rows, p.id ≠ id) ∨
  ∃ e s p, rs.lookup id = some e ∧ slot e = some s ∧ (t s.shared).1.to_proto false = ok p ∧
    p.id = id ∧ rows.filter (fun q => q.id == id) = [p] ∧
    rs'.lookup id = some (put (observed s (t s.shared).2 p) e)

def Keyed (t : Terminals) (rs : Table) : Prop :=
  ∀ x ∈ rs, ∀ s, slot x.2 = some s → (t s.shared).1.id = x.1

private theorem copied {x : Session} {p : Item} (valid : Valid x) (taken : x.to_proto false = ok p) :
    p.id = x.id := by
  obtain ⟨q, call, view⟩ := session x valid false
  obtain rfl : p = q := by simpa [taken] using call
  exact congrArg V2.Session.id view

private theorem members {t rs rs' rows} (h : Written t rs rs' rows) (keyed : Keyed t rs)
    (valid : ∀ s ∈ handles t rs, Valid s) : ∀ p ∈ rows, ∃ x ∈ rs, x.1 = p.id := by
  induction h with
  | untouched => simp
  | skip absent _ ih =>
    intro p member
    obtain ⟨x, found, same⟩ := ih (fun x h => keyed x (.tail _ h)) (by simpa [handles, absent] using valid) p member
    exact ⟨x, .tail _ found, same⟩
  | @select id e s row rs rs' rows present taken _ ih =>
    have all : ∀ x ∈ (t s.shared).1 :: handles t rs, Valid x := by simpa [handles, present] using valid
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, .head _, ((copied (all _ (.head _)) taken).trans (keyed _ (.head _) s present)).symm⟩
    · obtain ⟨x, found, same⟩ := ih (fun x h => keyed x (.tail _ h)) (fun x h => all x (.tail _ h)) p member
      exact ⟨x, .tail _ found, same⟩

theorem lookup {t rs rs' rows} (h : Written t rs rs' rows) (keyed : Keyed t rs)
    (valid : ∀ s ∈ handles t rs, Valid s) (order : rs.Pairwise fun x y => x.1 < y.1) (id : String) :
    Returned t rs rs' rows id := by
  induction h with
  | untouched => exact .inl ⟨rfl, by simp⟩
  | @skip key e rs rs' rows absent rest ih =>
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have keyed' : Keyed t rs := fun x h => keyed x (.tail _ h)
    have valid' : ∀ s ∈ handles t rs, Valid s := by simpa [handles, absent] using valid
    by_cases here : id = key
    · subst id
      refine .inl ⟨by simp, fun p member same => ?_⟩
      obtain ⟨x, found, eq⟩ := members rest keyed' valid' p member
      exact Std.lt_irrefl (by simpa [eq, same] using first x found)
    · simpa [Returned, List.lookup_cons, beq_eq_false_iff_ne.mpr here] using ih keyed' valid' order
  | @select key e s row rs rs' rows present taken rest ih =>
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have all : ∀ x ∈ (t s.shared).1 :: handles t rs, Valid x := by simpa [handles, present] using valid
    have keyed' : Keyed t rs := fun x h => keyed x (.tail _ h)
    have valid' : ∀ s ∈ handles t rs, Valid s := fun x h => all x (.tail _ h)
    have named : row.id = key := (copied (all _ (.head _)) taken).trans (keyed _ (.head _) s present)
    by_cases here : id = key
    · subst id
      have fresh : rows.filter (fun q => q.id == key) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p member same
        obtain ⟨x, found, eq⟩ := members rest keyed' valid' p member
        exact Std.lt_irrefl (by simpa [eq, beq_iff_eq.mp same] using first x found)
      exact .inr ⟨e, s, row, by simp, present, taken, named, by simp [named, fresh], by simp⟩
    · have other : key ≠ id := Ne.symm here
      simpa [Returned, List.lookup_cons, beq_eq_false_iff_ne.mpr here, named, other] using
        ih keyed' valid' order

theorem returned {size r after} (ready : Ready size r after) (t : Terminals) (rs : Table)
    (same : r.state.sessions.val = erased t rs) (order : rs.Pairwise fun x y => x.1 < y.1)
    (keyed : Keyed t rs) :
    ∃ count budget out b u more rs',
      entry.proto.limits.cap r.config.limits.page = ok count ∧
      budget.val = min r.config.limits.max_frame.val Std.Usize.max - 4096 ∧
      traverse t r.codec count budget after rs ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, false⟩ =
        ok (⟨out, b, u, more⟩, rs') ∧
      Registry.page_of r r.state after =
        ok ⟨out, (V2.Pages.finish (out.val.map project) more).next⟩ ∧
      ∀ id, Returned t rs rs' out.val id := by
  obtain ⟨count, budget, out, b, u, more, before, chosen, updated, rest, counted, limited, walked, split,
    _, wrote, _, _, _, called⟩ := page ready t rs same order
  refine ⟨count, budget, out, b, u, more, _, counted, limited, walked, called, fun id => ?_⟩
  rw [List.append_assoc] at split ⊢
  have valid : ∀ s ∈ handles t rs, Valid s := by
    intro s member
    apply ready.valid
    rwa [same, sameHandles]
  subst rs
  obtain ⟨_, ordered, apart⟩ := List.pairwise_append.mp order
  have keyed' : Keyed t (chosen ++ rest) := fun x h => keyed x (List.mem_append_right _ h)
  have valid' : ∀ s ∈ handles t (chosen ++ rest), Valid s := by
    intro s member
    exact valid s (by simp only [handles, List.filterMap_append, List.mem_append] at member ⊢; exact .inr member)
  have found := lookup wrote keyed' valid' ordered id
  cases earlier : before.lookup id with
  | none => simpa [Returned, List.lookup_append, earlier] using found
  | some e =>
    refine .inl ⟨by simp [List.lookup_append, earlier], fun p member named => ?_⟩
    obtain ⟨x, later, eq⟩ := members wrote keyed' valid' p member
    obtain ⟨front, back, rfl, _⟩ := List.lookup_eq_some_iff.mp earlier
    exact Std.lt_irrefl (by simpa [eq, named] using apart (id, e) (by simp) x later)

end Pages.Visit

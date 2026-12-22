import OrderBatch

open Aeneas Aeneas.Std Result order OrderLedger OrderMap OrderSlot OrderBatch
open ExitChoice V2.Summary

namespace OrderState

inductive Gone (src : Source) : Slots → List Action → Prop
  | stop {m} : Gone src m []
  | raw {m xs e} (other : Other src.id (erase m) e) (next : Gone src m xs) :
      Gone src m (.event (erase m) e :: xs)
  | delayed {m xs p m'} {row : Row} (id : row.id = src.id)
      (call : Registry.publish_summary ⟨m, none⟩ src.handle p (.SessionChanged row) = ok ⟨m', none⟩)
      (next : Gone src m' xs) : Gone src m xs
  | unrelated {m m' : Slots} {xs} (same : terminal (m' src.id) = terminal (m src.id))
      (next : Gone src m' xs) : Gone src m xs

inductive Run (src : Source) : State → List Action → Prop
  | stop {st} : Run src st []
  | reserve {st cut b after out xs} (held : Capture src st b cut) (released : Release src b after out)
      (next : Run src (finish st cut after out) xs) : Run src st xs
  | page {st : State} {s t home xs} {n : Std.U64} (here : st.slots src.id = some (Home.entry home s))
      (count : n.val = st.issued) (selected : s.observe n (src.row st.now) = ok t)
      (next : Run src {st with slots := put st.slots src.id home t} xs) :
      Run src st (.page ⟨st.now, st.now, true⟩ (src.row st.now) :: xs)
  | consume {st : State} {left tail right xs m sent} {p : Std.U64}
      (head : st.pending = left ++ (p.val :: tail) :: right)
      (call : Registry.publish_summary ⟨st.slots, none⟩ src.handle p
        (offer (src.exited p.val) (src.row (src.stamp p.val))) =
          ok ⟨m, some (offer (src.exited p.val) sent)⟩)
      (next : Run src {st with slots := m, pending := left ++ tail :: right} xs) :
      Run src st (.summary (src.item m st.now p.val sent) :: xs)
  | raw {st : State} {e xs} (other : Other src.id (erase st.slots) e) (next : Run src st xs) :
      Run src st (.event (erase st.slots) e :: xs)
  | unrelated {st : State} {m : Slots} {xs} (same : terminal (m src.id) = terminal (st.slots src.id))
      (next : Run src {st with slots := m} xs) : Run src st xs
  | take {st : State} {m xs} (call : Registry.retire ⟨st.slots, none⟩ src.id = ok (some src.handle, ⟨m, none⟩))
      (after : Gone src m xs) : Run src st xs

theorem granted {src st b cut xs} (held : Capture src st b cut)
    (rest : Run src ⟨cut, st.issued + b.size, List.range' (st.issued + 1) b.size :: st.pending, st.slots⟩ xs) :
    Run src st xs := by
  obtain ⟨after, out, released, _, stop, _, positions, _⟩ := OrderBatch.capture held
  exact .reserve held released (by unfold finish; rw [positions, stop]; exact rest)

structure Correct (src : Source) (now prior : Nat) (xs : List Action) : Prop where
  chosen : rows xs = select src.history prior (requests xs)
  ready : Available now (requests xs)
  source : ∀ c, .summary c ∈ xs → Pages.project c.raw = (src.history c.source.capture).view false
  exit : ∀ c, .summary c ∈ xs → c.kind = .exited → c.source.capture = src.finish
  others : ∀ m e, .event m e ∈ xs → Other src.id m e

private theorem done (src : Source) (now prior : Nat) : Correct src now prior [] :=
  ⟨rfl, trivial, by simp, by simp, by simp⟩

private theorem rawStep {src : Source} {now prior xs m e} (other : Other src.id m e) (tail : Correct src now prior xs) :
    Correct src now prior (.event m e :: xs) := by
  refine ⟨tail.chosen, tail.ready, ?_, ?_, ?_⟩
  · simpa using tail.source
  · simpa using tail.exit
  · intro k a member
    rcases List.mem_cons.mp member with eq | h
    · cases eq; exact other
    · exact tail.others _ _ h

theorem retired {src m xs} (trace : Gone src m xs) (absent : terminal (m src.id) = none)
    (now prior : Nat) : Correct src now prior xs := by
  induction trace with
  | stop => exact done ..
  | raw other _ ih => exact rawStep other (ih absent)
  | unrelated same _ ih => exact ih (same.trans absent)
  | @delayed m xs p m' row id call _ ih =>
    have stale : (terminal (m row.id)).map Slot.shared ≠ some src.handle := by simp [id, absent]
    have skip := (reject m row src.handle p stale).1
    cases ok_injective (call.symm.trans skip)
    exact ih absent

private theorem sameOffer (exit : Bool) {m m' : Slots} {s s' : Row}
    (eq : (⟨m, some (offer exit s)⟩ : Registry) = ⟨m', some (offer exit s')⟩) : m = m' ∧ s = s' := by
  cases exit <;> simpa [offer] using eq

theorem correct {src st xs} (trace : Run src st xs) {used high prior} (valid : Valid src st used high prior) :
    Correct src st.now prior xs := by
  induction trace generalizing used high prior with
  | stop => exact done ..
  | @reserve st cut b after out xs held released _ ih =>
    have later := held.later
    have h := ih (allocated valid held released)
    refine ⟨h.chosen, ?_, h.source, h.exit, h.others⟩
    have ready := h.ready
    cases e : requests xs with
    | nil => trivial
    | cons a l => rw [e] at ready; exact ⟨later.trans ready.1, ready.2⟩
  | raw other _ ih => exact rawStep other (ih valid)
  | unrelated same _ ih =>
    obtain ⟨s, here, saved⟩ := valid.live
    exact ih ⟨valid.allocated, valid.tracked, valid.current, valid.seen, valid.earlier, s, same.trans here, saved⟩
  | @take st m xs call after =>
    have eq := ok_injective (call.symm.trans (retire st.slots src.id).1)
    have same : m = withdrawn st.slots src.id := congrArg (fun p => p.2.sessions) eq
    exact retired after (same.symm ▸ (retire st.slots src.id).2.1) _ _
  | page here count selected _ ih =>
    have h := ih (valid.page here count selected)
    refine ⟨?_, ⟨le_rfl, le_rfl, fun _ => rfl, h.ready⟩, ?_, ?_, ?_⟩
    · simpa [requests, Action.request, rows, Action.row, select, Nat.max_eq_right valid.earlier,
        src.sample] using h.chosen
    · simpa using h.source
    · simpa using h.exit
    · simpa using h.others
  | @consume st left tail right xs m sent p head call _ ih =>
    obtain ⟨before, actual, expected, next⟩ := valid.consume head
    obtain ⟨rfl, rfl⟩ := sameOffer _ (ok_injective (expected.symm.trans call))
    have h := ih next
    refine ⟨?_, ⟨le_rfl, before, by simp [Source.item], h.ready⟩, ?_, ?_, ?_⟩
    · have same := h.chosen
      simpa [requests, Action.request, rows, Action.row, select, Source.item, src.sample] using same
    · intro c member
      rcases List.mem_cons.mp member with eq | other
      · cases eq; exact src.sample _
      · exact h.source c other
    · intro c member isExit
      rcases List.mem_cons.mp member with eq | other
      · cases eq
        exact src.ended _ (by simpa [Source.item, Source.kind] using isExit)
      · exact h.exit c other isExit
    · simpa using h.others

end OrderState

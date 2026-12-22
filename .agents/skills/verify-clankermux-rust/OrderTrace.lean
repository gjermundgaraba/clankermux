import OrderRun

open Aeneas Aeneas.Std Result order OrderMap OrderSlot
open ExitChoice V2.Summary

namespace OrderState

theorem samples (id : String) (snap : Nat → entry.pages.Session)
    (valid : ∀ i, Pages.Valid (snap i)) (key : ∀ i, (snap i).id = id)
    (stamp : Nat → Nat) (origin : stamp 0 = 0) (ordered : StrictMono stamp)
    (exited : Nat → Bool) (finish : Nat) (ended : ∀ i, exited i → stamp i = finish)
    (handle : Std.U64) :
    ∃ src : Source, src.id = id ∧ src.handle = handle ∧ src.stamp = stamp ∧ src.exited = exited ∧
      src.finish = finish ∧ src.history = Pages.full ∘ snap ∧
      ∀ i, (snap i).to_proto false = ok (src.row i) := by
  choose row call view using fun i => Pages.session (snap i) (valid i) false
  exact ⟨⟨id, handle, Pages.full ∘ snap, row, stamp, exited, finish, key, view, origin, ordered, ended⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, call⟩

def created (src : Source) (m : Slots) : Action :=
  .summary ⟨erase m, .created, ⟨0, 0, false⟩, src.row 0, src.row 0⟩

inductive Trace (src : Source) : List Action → Prop
  | launch {m : Slots} {s next xs} (home : Home) (fresh : m src.id = none)
      (init : Slot.new src.handle = ok s)
      (insert : Registry.insert_entry ⟨m, none⟩ src.id (home.entry s) (some (src.row 0)) =
        ok ⟨next, some (.SessionCreated (src.row 0))⟩)
      (run : Run src ⟨0, 0, [], next⟩ xs) : Trace src (created src next :: xs)
  | restore {m : Slots} {s next xs} (fresh : m src.id = none) (init : Slot.new src.handle = ok s)
      (insert : order.Map.insert m src.id (.Standalone s) = ok next)
      (run : Run src ⟨0, 0, [], next⟩ xs) : Trace src xs
  | before {xs m e} (other : Other src.id m e) (next : Trace src xs) : Trace src (.event m e :: xs)

theorem launch (src : Source) (m : Slots) (fresh : m src.id = none) (home : Home) :
    ∃ s, Slot.new src.handle = ok s ∧ ∀ xs, Run src ⟨0, 0, [], put m src.id home s⟩ xs →
      Trace src (created src (put m src.id home s) :: xs) := by
  obtain ⟨s, init, _, call⟩ := install m src.id home src.handle (src.row 0)
  exact ⟨s, init, fun _ run => .launch home fresh init call run⟩

private theorem fromStart {src : Source} {m s xs} (home : Home) (init : Slot.new src.handle = ok s)
    (run : Run src ⟨0, 0, [], put m src.id home s⟩ xs) : Correct src 0 0 xs := by
  obtain ⟨t, call, saved⟩ := initial src.handle (src.row 0)
  cases ok_injective (call.symm.trans init)
  apply correct run (Valid.initial _ saved)
  rw [OrderMap.read]
  cases home <;> rfl

theorem Trace.refinement {src xs} (trace : Trace src xs) : Selected src.id src.history src.finish xs := by
  induction trace with
  | @launch m s next xs home _ init insert run =>
    obtain ⟨t, call, _, placed⟩ := install m src.id home src.handle (src.row 0)
    cases ok_injective (call.symm.trans init)
    cases ok_injective (insert.symm.trans placed)
    have tail := fromStart home init run
    refine ⟨?_, ⟨le_rfl, le_rfl, by simp, tail.ready⟩, ?_, ?_, ?_, src.key⟩
    · simpa [rows, requests, Action.row, Action.request, created, select, src.sample] using tail.chosen
    · intro c member
      rcases List.mem_cons.mp member with eq | other
      · cases eq; exact src.sample 0
      · exact tail.source c other
    · simpa [created] using tail.exit
    · simpa [created] using tail.others
  | @restore m s next xs _ init insert run =>
    have same : put m src.id .standalone s = next := ok_injective insert
    subst next
    have tail := fromStart .standalone init run
    exact ⟨tail.chosen, tail.ready, tail.source, tail.exit, tail.others, src.key⟩
  | before other _ ih =>
    refine ⟨ih.chosen, ih.ready, ?_, ?_, ?_, src.key⟩
    · simpa using ih.source
    · simpa using ih.exit
    · intro m e member
      rcases List.mem_cons.mp member with eq | h
      · cases eq; exact other
      · exact ih.others _ _ h

theorem Trace.follows {src xs} (trace : Trace src xs) : Follows src.history 0 (rows xs) := by
  have refined := trace.refinement
  rw [refined.chosen]
  exact (selected _ le_rfl refined.ready).1

end OrderState

import PagesObservation
import V2.Pages

open Aeneas Aeneas.Std Result entry pages
open V2.Pages (charge fits fill finish)
namespace Pages

abbrev Item := proto.message.Session
abbrev Codec := _root_.pages.Codec Item
abbrev Bytes := alloc.vec.Vec Std.U8
abbrev Output := alloc.vec.Vec Item
abbrev Input := alloc.vec.into_iter.IntoIter (Guard Session)

def iterator (xs : List Session) (bound : xs.length ≤ Std.Usize.max) : Input :=
  alloc.vec.Vec.from xs bound

def listed (s : Session) := (full s).view false

private theorem advance (xs : List Session) (bound : xs.length ≤ Std.Usize.max) :
    alloc.vec.into_iter.IteratorIntoIter.next (iterator xs bound) =
      ok (xs.head?, iterator xs.tail (by simp; omega)) := by
  unfold iterator alloc.vec.into_iter.IteratorIntoIter.next
  split <;> rename_i e <;> simp at e <;> subst xs <;> simp

theorem encode (codec : Codec) (item : Item)
    (fits : (codec item).length ≤ Std.Usize.max) :
    serde_json.to_writer codec (alloc.vec.Vec.new Std.U8) item =
      ok (some (), alloc.vec.Vec.from (codec item) fits) := by
  simp [serde_json.to_writer, fits]

set_option maxHeartbeats 1000000 in
theorem loopPage (size : V2.Session → Nat) (codec : Codec)
    (encoded : ∀ x, (codec x).length = size (project x))
    (count budget : Std.Usize) (xs : List Session) (valid : ∀ s ∈ xs, Valid s)
    (cap : xs.length ≤ Std.Usize.max)
    (sent : Output) (buffer : Bytes) (used : Std.Usize)
    (within : sent.val.length ≤ count.val)
    (paid : used.val = charge size (sent.val.map project))
    (room : used.val + charge size (xs.map listed) ≤ Std.Usize.max) :
    ∃ out more,
      Registry.page_of_loop (iterator xs cap) codec count budget sent buffer used = ok (out, more) ∧
        finish (out.val.map project) more =
          fill size count.val budget.val (sent.val.map project) (xs.map listed) := by
  induction xs generalizing sent buffer used with
  | nil =>
    refine ⟨sent, false, ?_, rfl⟩
    unfold Registry.page_of_loop
    rw [loop.eq_1]
    simp [Registry.page_of_loop.body, advance]
  | cons x xs ih =>
    have cap' : xs.length ≤ Std.Usize.max := by simp only [List.length_cons] at cap; omega
    simp only [List.map_cons, fill]
    unfold Registry.page_of_loop
    rw [loop.eq_1]
    have val : sent.len.val = sent.val.length := by simp
    by_cases stop : sent.val.length = count.val
    · have atLimit := UScalar.eq_of_val_eq (val.trans stop)
      refine ⟨sent, true, ?_, ?_⟩
      · simp [Registry.page_of_loop.body, advance, atLimit]
      · simp [fits, stop]
    have lt : sent.val.length < count.val := by omega
    have ne : sent.len ≠ count := fun e => stop (by rw [← val, e])
    obtain ⟨t, obs, view⟩ := session x (valid x (by simp)) false
    change project t = listed x at view
    have cost := (encoded t).trans (congrArg size view)
    have add : used.val + (size (listed x) + 1) + charge size (xs.map listed) ≤ Std.Usize.max := by
      simpa [charge, Nat.add_assoc] using room
    have can : (codec t).length ≤ Std.Usize.max := by omega
    let buf : Bytes := .from (codec t) can
    have len : buf.len.val = size (listed x) := by simp [buf, cost]
    obtain ⟨n, increment, nv⟩ := specResult
      (UScalar.add_spec (x := buf.len) (y := 1#usize) (by scalar_tac))
    obtain ⟨next, sum, nextVal⟩ := specResult
      (UScalar.add_spec (x := used) (y := n) (by scalar_tac))
    have amt : next.val = used.val + (size (listed x) + 1) := by scalar_tac
    have nextPaid : next.val = charge size (sent.val.map project ++ [listed x]) := by
      simp [charge, amt, paid]
    have accepts : fits size count.val budget.val (sent.val.map project ++ [listed x]) =
        (sent.val.isEmpty || decide (next.val ≤ budget.val)) := by
      cases h : sent.val <;> simp [h] at within lt nextPaid ⊢ <;> simp [fits, ← nextPaid, lt]; omega
    have each : Registry.page_of_loop.body codec count budget (iterator (x :: xs) cap) sent buffer used =
        (if sent.val.isEmpty || decide (next.val ≤ budget.val) then do
          let more ← sent.push t
          ok (ControlFlow.cont (iterator xs cap', more, buf, next))
        else ok (.done (sent, true))) := by
      simp [buf] at increment
      simp [Registry.page_of_loop.body, advance, ne, Guard.lock, core.option.Option.unwrap, obs,
        alloc.vec.Vec.clear, encode codec t can, core.option.Option.expect]
      simp [increment, sum, alloc.vec.Vec.is_empty, buf]
      split_ifs <;> first | rfl | grind
    simp only [each, accepts]
    split
    next yes =>
      obtain ⟨out, push, appended⟩ := specResult (sent.push_spec t (by scalar_tac))
      have pr : out.val.map project = sent.val.map project ++ [listed x] := by simp [appended, view]
      obtain ⟨last, more, call, result⟩ := ih (fun s h => valid s (by simp [h])) cap' out buf next
        (by simp [appended]; omega) (by rw [pr]; exact nextPaid) (by omega)
      refine ⟨last, more, ?_, by rw [pr] at result; exact result⟩
      simp [push]
      exact call
    next no => exact ⟨sent, true, by simp, rfl⟩

end Pages

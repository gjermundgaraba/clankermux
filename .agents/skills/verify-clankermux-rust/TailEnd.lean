import Ground
import TailStream

open Aeneas Aeneas.Std Result text_filter V2.Tail

namespace TailCaller

abbrev Boundary := Std.Usize × Std.Usize

private theorem cut (xs ys : List Char) :
    V2.fitting (xs ++ ys) (String.ofList xs).utf8ByteSize = xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c cs =>
      have := c.utf8Size_pos
      simp [V2.fitting, Nat.ne_of_gt this]
  | cons c xs ih =>
    rw [show String.ofList (c :: xs) = String.singleton c ++ String.ofList xs by
          apply String.toList_injective; simp, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    simp [V2.fitting, ih]

def Saved (boundary : Boundary) (text current : String) : Prop :=
  ∃ more, current = text ++ more ∧ text.utf8ByteSize = boundary.2.val

theorem restore (boundary : Boundary) (text current : String) (h : Saved boundary text current) :
    alloc.string.String.truncate current boundary.2 = ok text := by
  obtain ⟨more, rfl, eq⟩ := h
  have exactCut : V2.truncate (text ++ more) boundary.2.val = text := by
    unfold V2.truncate
    rw [String.toList_append, ← eq, show text.utf8ByteSize = (String.ofList text.toList).utf8ByteSize by simp, cut]
    simp
  simp only [alloc.string.String.truncate, exactCut]
  simp [← eq]

def sample (p : Filter) (atOffset : Std.Usize) (boundary : Boundary) (saved : String)
    (pending : Option Std.Usize) : Scan :=
  ⟨state p, atOffset.val, Wait.phase p.vt, ⟨saved, boundary.1.val⟩, pending.map UScalar.val⟩

noncomputable def finish (p : Filter) (n : Std.Usize) (boundary : Boundary)
    (pending : Option Std.Usize) (limit budget : Std.Usize) (ended : Bool) :=
  p.settle n boundary pending limit budget ended '�'

def Ended (actual : Result (text_filter.Ran × Filter)) (spec : V2.Tail.Ran) :=
  ∃ r q, actual = ok (r, q) ∧ ⟨q.out, r.consumed.val, r.unfinished⟩ = spec

theorem groundReady (v : entry.vt.Vt) : text_filter.is_ground v =
    ok (!(Wait.phase v != .ground)) := by cases v <;> simp [is_ground, entry.vt.Vt.Insts.CoreCmpPartialEqVt.eq, entry.vt.Vt.read_discriminant, Wait.phase]

theorem settle (p : Filter) (n : Std.Usize) (boundary : Boundary) (saved : String)
    (pending : Option Std.Usize) (limit budget : Std.Usize) (ended : Bool)
    (suffix : Saved boundary saved p.out)
    (paid : p.json.val = V2.Json.textBytes p.out) (fits : p.json.val ≤ budget.val)
    (room : p.json.val + 3 ≤ Std.Usize.max) :
    Ended (finish p n boundary pending limit budget ended)
      (V2.Tail.settle limit.val budget.val ended (.more (sample p n boundary saved pending))) := by
  obtain ⟨k, size⟩ := boundary
  have keep := restore (k, size) saved p.out suffix
  dsimp only at keep
  let q := { p with utf8 := alloc.vec.Vec.new Std.U8 }
  obtain ⟨next, call, cost, view, _⟩ := TailCaller.cost q '�' (by change UScalar.inBounds .Usize (p.json.val + 3); scalar_tac)
  have written : next.out = p.out.push '�' := congrArg Text.value view
  obtain ⟨sum, add, total⟩ := checkedSum p.json 3#usize (show UScalar.inBounds .Usize (p.json.val + 3) by scalar_tac) (by rfl)
  unfold q at call
  unfold finish
  simp only [Filter.settle, groundReady, alloc.vec.Vec.is_empty, bind_ok,
    Filter.settle.closure.Insts.CoreOpsFunctionFnTupleUsizeRan.call,
    core.option.Option.is_none, alloc.vec.Vec.clear, call, add]

  have cap : V2.Json.textBytes p.out ≤ budget.val := paid ▸ fits
  have price : V2.Json.textBytes (p.out.push '�') = sum.val := by
    rw [total, paid, String.push_eq_append, V2.Json.appendText]
    rfl
  cases pending <;> cases ended <;> by_cases pendingText : p.utf8.val = [] <;>
    by_cases ground : Wait.phase p.vt = .ground <;>
    simp [Ended, V2.Tail.settle, sample, Scan.openGroup, Scan.point, Point.report, Text.resolve,
      Text.emit, state, ground, pendingText,
      price, cap, keep, Option.filter] <;> split_ifs <;> simp [written] <;> omega

end TailCaller

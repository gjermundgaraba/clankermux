module
public import OptimizedWire.Funs
public import V2.Wire
@[expose] public section

open Aeneas Aeneas.Std Result
namespace Lookup

open Optimized.frame
open Optimized.core.iter.adapters.copied.Copied.Insts
open FrameType.from_u8.closure.Insts

def kind : FrameType → V2.FrameKind
  | .Hello => .hello
  | .Request => .request
  | .Open => .open
  | .Input => .input
  | .Viewport => .viewport
  | .Close => .close
  | .Welcome => .welcome
  | .Reply => .reply
  | .Event => .event
  | .Error => .error
  | .Attached => .attached
  | .Snapshot => .snapshot
  | .SnapshotReady => .snapshotReady
  | .SnapshotEnd => .snapshotEnd
  | .Output => .output
  | .Resized => .resized
  | .Exited => .exited
  | .Gap => .gap
  | .Closed => .closed

theorem discriminant (t : FrameType) : (read_discriminant t : Std.U8).bv = (kind t).tag := by
  cases t <;> rfl

theorem allKinds : FrameType.ALL.val.map kind = V2.FrameKind.all := by
  simp [FrameType.ALL, kind, V2.FrameKind.all]

private theorem search (b : Std.U8) (s : Slice FrameType) (i : Nat) (xs : List FrameType)
    (h : s.val.drop i = xs) :
    (do
      let (o, _) ← core.iter.traits.iterator.Iterator.find.default
        (CoreIterTraitsIteratorIterator (core.iter.traits.iterator.IteratorSliceIter FrameType)
          FrameType.Insts.CoreMarkerCopy)
        CoreOpsFunctionFnMutTupleShared1FrameTypeBool
        ⟨⟨s, i⟩⟩ b
      ok o) = ok (xs.find? fun t => read_discriminant t = b) := by
  induction xs generalizing i with
  | nil =>
    rw [List.drop_eq_nil_iff] at h
    rw [core.iter.traits.iterator.Iterator.find.default.eq_1]
    simp [CoreIterTraitsIteratorIterator, CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      not_lt.mpr h]
  | cons x xs ih =>
    have lt : i < s.val.length := by
      have := congrArg List.length h
      simp at this
      omega
    have he : s[i] = x := by
      have := congrArg List.head? h
      simpa [lt] using this
    have ht : s.val.drop (i+1) = xs := by rw [← List.drop_drop, h]; rfl
    rw [core.iter.traits.iterator.Iterator.find.default.eq_1]
    simp [CoreIterTraitsIteratorIterator, CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      lt, CoreOpsFunctionFnMutTupleShared1FrameTypeBool,
      CoreOpsFunctionFnMutTupleShared1FrameTypeBool.call_mut, UScalar.cast, lift]
    erw [he, List.find?_cons]
    have cast : (UScalar.mk (read_discriminant x).bv : Std.U8) = read_discriminant x := rfl
    erw [cast]
    by_cases hit : read_discriminant x = b
    · simp [hit]
    · simp [hit]
      exact ih (i+1) ht

theorem lookupByte (b : Std.U8) :
    ∃ found, FrameType.from_u8 b = ok found ∧ found.map kind = V2.decodeTag b.bv := by
  simp only [FrameType.from_u8, core.slice.iter.Iter.new, core.slice.Slice.iter, bind_ok]
  rw [search b FrameType.ALL 0 FrameType.ALL.val (by rfl)]
  refine ⟨_, rfl, ?_⟩
  rw [V2.decodeTag, ← allKinds, List.find?_map]
  have same : (fun t : FrameType => decide (read_discriminant t = b)) =
      ((fun k : V2.FrameKind => k.tag == b.bv) ∘ kind) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [← discriminant]
    exact ⟨congrArg U8.bv, congrArg (@UScalar.mk UScalarTy.U8)⟩
  rw [same]

end Lookup

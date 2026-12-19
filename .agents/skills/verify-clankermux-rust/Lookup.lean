import Wire.Funs
import Wire.TagTable

open Aeneas Aeneas.Std Result
namespace Lookup

open proto.frame
open proto.core.iter.adapters.copied.Copied.Insts
open FrameType.from_u8.closure.Insts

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

theorem lookupByte (b : Std.U8) : FrameType.from_u8 b = ok (tagType b) := by
  simp only [FrameType.from_u8, core.slice.iter.Iter.new, core.slice.Slice.iter, bind_ok]
  rw [search b FrameType.ALL 0 FrameType.ALL.val (by rfl)]
  cases h : FrameType.ALL.val.find? (fun t => read_discriminant t = b) with
  | some t =>
    have matchTag := List.find?_some h
    have ht : tag t = b := of_decide_eq_true matchTag
    rw [(protocolTags b t).mpr ht]
  | none =>
    cases ht : tagType b with
    | none => rfl
    | some t =>
      have listed : t ∈ FrameType.ALL.val := by cases t <;> simp [FrameType.ALL]
      have hn := List.find?_eq_none.mp h t listed
      exact False.elim (hn (decide_eq_true ((protocolTags b t).mp ht)))

end Lookup

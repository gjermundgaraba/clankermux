import Library

open Aeneas Aeneas.Std Result core.ops.function core.iter.traits.iterator

namespace IteratorProof

theorem mapSlice {A B : Type} (f : FnMut Unit A B) (g : A → B)
    (call : ∀ x, f.call_mut () x = ok (g x, ()))
    (s : Slice A) (i : Nat) (acc : List B) :
    alloc.vec.FromIteratorVec.iterToList
      {next := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next (IteratorSliceIter A) f}
      ⟨⟨s, i⟩, ()⟩ acc = ok (acc.reverse ++ (s.val.drop i).map g) := by
  rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
  by_cases h : i < s.val.length
  · have step := mapSlice f g call s (i + 1) (g s.val[i] :: acc)
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next, call, h]
    rw [List.drop_eq_getElem_cons (l := s.val.map g) (by simpa using h)]
    simpa using! step
  · simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next, h, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
termination_by s.val.length - i

open alloc.vec.into_iter

theorem intoIter {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.IntoIteratorVec.into_iter v = ok (show IntoIter T from v) := by rfl

theorem nextEmpty {T : Type} (v : IntoIter T) (h : v.val = []) :
    IteratorIntoIter.next v = ok (none, v) := by
  unfold IteratorIntoIter.next
  split <;> simp_all

def iterOf {T : Type} (xs : List T) (fits : xs.length ≤ Std.Usize.max) : IntoIter T :=
  alloc.vec.Vec.from xs fits

theorem nextSome {T : Type} (v : IntoIter T) {x : T} {xs : List T}
    (h : v.val = x :: xs) (fits : xs.length ≤ Std.Usize.max) :
    IteratorIntoIter.next v = ok (some x, iterOf xs fits) := by
  unfold IteratorIntoIter.next
  split <;> simp_all [iterOf]

end IteratorProof

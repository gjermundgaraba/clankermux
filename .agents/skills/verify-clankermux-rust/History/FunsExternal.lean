module
public import History.Types
@[expose] public section
open Aeneas Aeneas.Std Result entry
noncomputable section

namespace alloc.collections.vec_deque
def VecDeque.iter {T A : Type} (q : VecDeque T A) : Result (iter.Iter T) := ok q.items
def VecDeque.Insts.CoreConvertFromVec.from {T : Type} (A : Type)
    (v : alloc.vec.Vec T) : Result (VecDeque T A) := ok ⟨v.val, 0⟩
def iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
    {T : Type} (xs : List T) := ok (xs.getLast?, xs.dropLast)
end alloc.collections.vec_deque

def core.iter.traits.double_ended.DoubleEndedIterator.rfind.default {I P T : Type}
    (d : core.iter.traits.double_ended.DoubleEndedIterator I T)
    (p : core.ops.function.FnMut P T Bool)
    (it : I) (f : P) : Result (Option T × I) := do
  let (x, rest) ← d.next_back it
  match x with
  | none => ok (none, rest)
  | some x =>
    let (hit, f') ← p.call_mut f x
    if hit then ok (some x, rest) else
      core.iter.traits.double_ended.DoubleEndedIterator.rfind.default d p rest f'
partial_fixpoint

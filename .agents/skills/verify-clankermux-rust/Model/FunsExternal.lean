module
public import Model.Types
@[expose] public section
open Aeneas Aeneas.Std Result entry
noncomputable section
namespace core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds
def start_bound {T : Type} (_ : core.ops.range.RangeTo T) : Result (entry.core.ops.range.Bound T) := ok .Unbounded
def end_bound {T : Type} (r : core.ops.range.RangeTo T) : Result (entry.core.ops.range.Bound T) := ok (.Excluded r.end)
end core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds
namespace alloc.collections.vec_deque
def VecDequeTGlobal.new (T : Type) : Result (VecDeque T alloc.alloc.Global) := ok ⟨[]⟩
namespace VecDeque
variable {T A : Type}
def front (q : VecDeque T A) := ok q.items.head?
def pop_front (q : VecDeque T A) : Result (Option T × VecDeque T A) := ok (q.items.head?, ⟨q.items.tail⟩)
def push_back (q : VecDeque T A) (x : T) : Result (VecDeque T A) := ok ⟨q.items ++ [x]⟩
def len (q : VecDeque T A) := UScalar.tryMk .Usize q.items.length
def drain (_ : entry.core.ops.range.RangeBounds (core.ops.range.RangeTo Std.Usize) Std.Usize)
    (q : VecDeque T A) (r : core.ops.range.RangeTo Std.Usize) : Result (Unit × VecDeque T A) :=
  if r.end.val ≤ q.items.length then ok ((), ⟨q.items.drop r.end.val⟩) else fail .panic
def Insts.CoreIterTraitsCollectExtendSharedAT.extend
    (_ : core.marker.Copy T)
    (_ : core.iter.traits.collect.IntoIterator (Slice T) T (core.slice.iter.Iter T))
    (q : VecDeque T A) (s : Slice T) : Result (VecDeque T A) := ok ⟨q.items ++ s.val⟩
end VecDeque
end alloc.collections.vec_deque

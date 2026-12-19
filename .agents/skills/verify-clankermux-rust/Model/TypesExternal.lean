module
public import Aeneas
@[expose] public section
namespace alloc.collections.vec_deque
structure VecDeque (T A : Type) where
  items : List T
  splitAt : Nat
end alloc.collections.vec_deque

module
public import KeyScan.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace key_scan
noncomputable section

abbrev core.slice.Slice.first {T : Type} := @entry.core.slice.Slice.first T

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    {T P : Type} (test : core.ops.function.FnMut P T Bool)
    (it : core.slice.iter.Iter T) (state : P) :
    Result (Option Std.Usize × core.slice.iter.Iter T) := do
  let (n, rest) ← recent.locate test (it.slice.val.drop it.i) state
  let next := { it with i := it.slice.val.length - rest.length }
  match n with
  | none => ok (none, next)
  | some i => do
    let idx ← UScalar.tryMk .Usize i
    ok (some idx, next)

abbrev core.option.Option.filter {T P : Type} := @entry.core.option.Option.filter T P

def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type}
    (_ : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) := ok .Unbounded

def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type}
    (r : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) := ok (.Excluded r.end)

def alloc.vec.Vec.drain {T : Type} (A : Type) {R : Type}
    (bounds : core.ops.range.RangeBounds R Std.Usize) (v : alloc.vec.Vec T) (r : R) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) := do
  let first ← bounds.start_bound r
  let last ← bounds.end_bound r
  match first, last with
  | .Unbounded, .Excluded n =>
    if n.val ≤ v.val.length then ok (v.val.take n.val, ⟨Slice.from (v.val.drop n.val) (by scalar_tac)⟩)
    else fail .panic
  | _, _ => fail .panic

def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next {T A : Type}
    (xs : alloc.vec.drain.Drain T A) := ok (xs.head?, xs.tail)

def std.time.Instant.Insts.CoreOpsArithAddDurationInstant.add (t d : Nat) := ok (t + d)

end
end key_scan

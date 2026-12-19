module
public import Wire.Types
@[expose] public section
open Aeneas Aeneas.Std Result proto

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) (_ : Option Never) : Result (Option T) := ok none

def core.slice.Slice.split_at_checked {T : Type} (s : Slice T) (n : Std.Usize) :
    Result (Option (Slice T × Slice T)) := do
  if n.val ≤ s.length then
    let parts ← core.slice.Slice.split_at s n
    ok (some parts)
  else ok none

def tagType (b : Std.U8) : Option frame.FrameType :=
  match b.val with
  | 0x01 => some .Hello
  | 0x02 => some .Request
  | 0x10 => some .Open
  | 0x11 => some .Input
  | 0x12 => some .Viewport
  | 0x13 => some .Close
  | 0x81 => some .Welcome
  | 0x82 => some .Reply
  | 0x83 => some .Event
  | 0x8f => some .Error
  | 0x90 => some .Attached
  | 0x91 => some .Snapshot
  | 0x92 => some .SnapshotReady
  | 0x93 => some .SnapshotEnd
  | 0x94 => some .Output
  | 0x95 => some .Resized
  | 0x96 => some .Exited
  | 0x97 => some .Gap
  | 0x99 => some .Closed
  | _ => none

def frame.FrameType.from_u8 (b : Std.U8) := ok (tagType b)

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

module
public import Wire.Types
@[expose] public section
open Aeneas Aeneas.Std Result proto proto.frame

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

def tag (t : FrameType) : Std.U8 := read_discriminant t

theorem lookupTag (t : FrameType) : tagType (tag t) = some t := by
  cases t <;> rfl

theorem protocolTags (b : Std.U8) (t : FrameType) : tagType b = some t ↔ tag t = b := by
  constructor
  · unfold tagType
    split <;> intro eq <;> cases eq
    all_goals apply UScalar.eq_of_val_eq; exact (by assumption : b.val = _).symm
  · rintro rfl; exact lookupTag t

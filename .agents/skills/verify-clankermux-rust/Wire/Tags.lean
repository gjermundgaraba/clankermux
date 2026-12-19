module
public import Wire.Types
public import V2.Wire
@[expose] public section
open Aeneas Aeneas.Std Result proto.frame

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

def frameType : V2.FrameKind → FrameType
  | .hello => .Hello
  | .request => .Request
  | .open => .Open
  | .input => .Input
  | .viewport => .Viewport
  | .close => .Close
  | .welcome => .Welcome
  | .reply => .Reply
  | .event => .Event
  | .error => .Error
  | .attached => .Attached
  | .snapshot => .Snapshot
  | .snapshotReady => .SnapshotReady
  | .snapshotEnd => .SnapshotEnd
  | .output => .Output
  | .resized => .Resized
  | .exited => .Exited
  | .gap => .Gap
  | .closed => .Closed

theorem kindFrameType (k : V2.FrameKind) : kind (frameType k) = k := by cases k <;> rfl

theorem frameTypeKind (t : FrameType) : frameType (kind t) = t := by cases t <;> rfl

def tag (t : FrameType) : Std.U8 := read_discriminant t

theorem discriminant (t : FrameType) : (tag t).bv = (kind t).tag := by cases t <;> rfl

def tagType (b : Std.U8) := (V2.decodeTag b.bv).map frameType

theorem lookupTag (t : FrameType) : tagType (tag t) = some t := by
  rw [tagType, discriminant, (V2.decodeTag_iff _ _).mpr rfl, Option.map_some, frameTypeKind]

theorem protocolTags (b : Std.U8) (t : FrameType) : tagType b = some t ↔ tag t = b := by
  constructor
  · intro h
    obtain ⟨k, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have ht := (V2.decodeTag_iff _ _).mp he
    rw [← kindFrameType k, ← discriminant] at ht
    exact congrArg (@UScalar.mk UScalarTy.U8) ht
  · rintro rfl; exact lookupTag t

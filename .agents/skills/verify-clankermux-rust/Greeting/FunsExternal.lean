module
public import Greeting.Types
public import Gate.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace greeting

abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def alloc.string.ToString.Blanket.to_string (_ : core.fmt.Display Str) :=
  alloc.string.String.Insts.CoreConvertFromShared0Str.from

def decode {T : Type} (k : proto.frame.FrameType) (r : Except Std.Usize T) : core.result.Result T Error :=
  match r with
  | .ok x => .Ok x
  | .error e => .Err (.Payload k e)

def Frame.welcome (f : Frame) (p : Parser) := ok (decode f.header.frame_type (p.welcome (f.payload.val.map U8.bv)))

def Frame.error (f : Frame) (p : Parser) := ok (decode f.header.frame_type (p.error (f.payload.val.map U8.bv)))

def tag : departure.Tag → proto.frame.FrameType
  | .Hello => .Hello
  | .Request => .Request
  | .Open => .Open
  | .Input => .Input
  | .Viewport => .Viewport
  | .Close => .Close
  | .Welcome => .Welcome
  | .Reply => .Reply
  | .Event => .Event
  | .Error => .Error
  | .Attached => .Attached
  | .Snapshot => .Snapshot
  | .SnapshotReady => .SnapshotReady
  | .SnapshotEnd => .SnapshotEnd
  | .Output => .Output
  | .Resized => .Resized
  | .Exited => .Exited
  | .Gap => .Gap
  | .Closed => .Closed

def Decoder.next_frame (d : Decoder) (max : Std.U64) :
    Result (core.result.Result (Option (proto.frame.Header × departure.Bytes)) WireError × Decoder) := do
  let (r,d') ← _root_.proto.frame.FrameDecoder.next_frame d max
  let part : core.result.Result (Option (proto.frame.Header × departure.Bytes)) WireError :=
    match r with
    | .Err e => .Err e
    | .Ok o => .Ok (o.map fun (h,b) => (⟨tag h.frame_type,h.channel,h.length⟩,b))
  ok (part,d')

def encode_json_frame (e : Encoder) (kind : proto.frame.FrameType) (ch : Std.U32)
    (h : proto.message.Hello) :=
  ok (e (proto.frame.FrameType.read_discriminant kind) ch h.version h.client.name h.client.version
    h.engine h.capabilities.val)

def written : Option Std.Usize → core.result.Result Unit Std.Usize
  | none => .Ok ()
  | some k => .Err k

def Writer.write_all (w : Writer) (b : Slice Std.U8) :=
  ok (written (w.write b.val),{w with log := w.log ++ [some b.val]})

def Writer.flush (w : Writer) :=
  ok (written w.flushed,{w with log := w.log ++ [none]})

abbrev Decoder.push := _root_.proto.frame.FrameDecoder.push

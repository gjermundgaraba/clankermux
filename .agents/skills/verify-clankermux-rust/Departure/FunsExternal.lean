module
public import Departure.Types
public import Gate.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace departure

def tag : proto.frame.FrameType → Tag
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

def encode_frame (t : proto.frame.FrameType) (ch : Std.U32) (body : Slice Std.U8) (e : Env) :=
  e.pack (tag t) ch body

def encode_json_frame (t : proto.frame.FrameType) (ch : Std.U32) (body : Body) (e : Env) :=
  ok (e.encode (tag t) ch body)

def Connection.serialize (s : Connection) (body : Body) :
    Result (core.result.Result Bytes String × Connection) :=
  let r : core.result.Result Bytes String := match s.env.json body with
    | .ok data => .Ok data
    | .error e => .Err e
  ok (r,{s with sent := s.sent ++ [.serialize body]})

def Connection.ended (s : Connection) :=
  ok (s.env.prior.map Error.Prior,{s with sent := s.sent ++ [Observed.ended]})

def Connection.send_frame (s : Connection) (bytes : Bytes) :
    Result (core.result.Result Unit Error × Connection) :=
  let result : core.result.Result Unit Error := match s.env.sent bytes with
    | some e => .Err (.Prior e)
    | none => .Ok ()
  ok (result,{s with sent := s.sent ++ [.offer bytes]})

abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def request (r : proto.message.Request Object) := ok (Body.request r.id r.method r.params)
def attached (a : proto.message.Open) := ok (Body.openChannel a)

def note (s : Connection) (e : Observed) := {s with sent := s.sent ++ [e]}

def Connection.at_lock (s : Connection) := ok (s.env.atLock.map Error.Prior,note s .locked)
def Connection.occupied (s : Connection) (ch : Std.U32) := ok (s.env.occupied ch,note s (.occupied ch))
def Connection.register (s : Connection) (ch : Std.U32) (slot : Channel) :=
  match slot with
  | .Open tx => ok (note s (.register ch tx))
def Connection.channel (s : Connection) (n : Std.Usize) :=
  ok ((s.env.inbox,s.env.inbox),note s (.newInbox n s.env.inbox))
def Connection.allocate (s : Connection) := ok (s.env.next,note s (.allocate s.env.next))
def Connection.reply_pair (s : Connection) := ok ((s.env.reply,s.env.reply),note s (.pair s.env.reply))
def Connection.insert (s : Connection) (id : Std.I64) (tx : ReplySender) := ok (note s (.insert id tx))
def Connection.remove (s : Connection) (id : Std.I64) := ok (note s (.remove id))

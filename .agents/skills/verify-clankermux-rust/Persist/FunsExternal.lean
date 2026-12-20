module
public import History.Funs
public import Status.Funs
public import Model.Funs
public import Launch.FunsExternal
public import Persist.Types
@[expose] public section
open Aeneas Aeneas.Std Result persist V2.Persist
noncomputable section
abbrev os.Sys := os.Device ParkFile

def core.option.Option.or_else {T F : Type} (k : core.ops.function.FnOnce F Unit (Option T))
    (x : Option T) (f : F) : Result (Option T) :=
  match x with
  | some _ => ok x
  | none => k.call_once f ()

def core.result.Result.is_ok_and {T E F : Type} (k : core.ops.function.FnOnce F T Bool)
    (r : core.result.Result T E) (f : F) : Result Bool :=
  match r with
  | .Ok y => k.call_once f y
  | .Err _ => Aeneas.Std.Result.ok false

def os.bytes (s : Slice Std.U8) : List UInt8 := s.val.map (fun n => UInt8.ofNat n.val)
def os.text (s : Str) := String.fromUTF8! (ByteArray.mk (os.bytes s).toArray)
def os.Env.var_os (env : os.Env) (s : Str) := ok (env (os.text s))
def os.OsString.is_empty (s : String) := ok s.isEmpty
def os.Path.from (s : String) := ok [s]
def P.Insts.CoreOpsFunctionFnOnceTupleOsStringPath.call_once
    (f : String → Result os.Path) (s : String) := f s
def os.Path.literal (s : Str) := ok [os.text s]
def os.Path.join (p : Path) (s : Str) := ok (p ++ [os.text s])
def os.Path.join_id (p : Path) (s : String) := ok (p ++ [s])
def os.Path.join_string (p : Path) (s : String) := ok (p ++ [s])
def os.Path.parent (p : Path) := ok (if p.isEmpty then none else some p.dropLast)
def os.Path.is_dir (p : Path) (sys : os.Sys) := ok (sys.existsDir p)
def os.Entry.parsed (e : os.Entry) : Result (core.result.Result Std.U64 persist.Error) :=
  ok (match e.number with | some n => .Ok n | none => .Err .Other)
def os.Entry.path (e : os.Entry) := ok e.entryPath

def os.answer {T : Type} (w : World) (v : T) : core.result.Result T persist.Error :=
  if w.answer then .Ok v else .Err .Other

def os.advance (sys : os.Sys) (op : Operation) := {sys with world := sys.world.issue op}
def os.call {T : Type} (sys : os.Sys) (op : Operation) (v : T) :=
  ok (os.answer sys.world v, os.advance sys op)

def os.File.open (sys : os.Sys) (p : Path) := os.call sys (.directory p) p
def os.File.write_all (p : Path) (sys : os.Sys) (b : Slice Std.U8) :=
  ok (os.answer sys.world (), p, os.advance sys (.write p (os.bytes b)))
def os.File.sync_all (p : Path) (sys : os.Sys) := os.call sys (.sync p) ()

def os.OpenOptions.new : Result Flags := ok {}
def os.OpenOptions.write (o : Flags) (b : Bool) := ok ({o with write := b}, @id Flags)
def os.OpenOptions.create (o : Flags) (b : Bool) := ok ({o with create := b}, @id Flags)
def os.OpenOptions.create_new (o : Flags) (b : Bool) := ok ({o with exclusive := b}, @id Flags)
def os.OpenOptions.truncate (o : Flags) (b : Bool) := ok ({o with truncate := b}, @id Flags)
def os.OpenOptions.mode (o : Flags) (m : Std.U32) := ok ({o with mode := m.val}, @id Flags)
def os.OpenOptions.open (o : Flags) (sys : os.Sys) (p : Path) := os.call sys (.file p o) p

def os.DirBuilder.new : Result os.DirBuilder := ok {}
def os.DirBuilder.recursive (d : os.DirBuilder) (b : Bool) :=
  ok ({d with parents := b}, @id os.DirBuilder)
def os.DirBuilder.mode (d : os.DirBuilder) (m : Std.U32) :=
  ok ({d with bits := m.val}, @id os.DirBuilder)
def os.DirBuilder.create (d : os.DirBuilder) (sys : os.Sys) (p : Path) :=
  os.call sys (.mkdir p d.parents d.bits) ()

def os.flock (sys : os.Sys) (p : Path) (op : FlockOperation) :
    Result (core.result.Result Unit Errno × os.Sys) :=
  let effect := match op with
    | .NonBlockingLockExclusive => Operation.lock p true
    | .NonBlockingLockShared => .lock p false
    | .Unlock => .unlock p
  ok (if sys.world.answer then .Ok () else .Err (if sys.busy then .WOULDBLOCK else .Other),
      os.advance sys effect)

def os.from_errno (e : Errno) :=
  ok (match e with | .WOULDBLOCK => persist.Error.Busy | .Other => .Other)
def os.remove_dir_all (sys : os.Sys) (p : Path) := os.call sys (.removeTree p) ()
def os.remove_file (sys : os.Sys) (p : Path) := os.call sys (.unlink p) ()
def os.rename (sys : os.Sys) (src dst : Path) := os.call sys (.publish src dst) ()
def os.read_dir (sys : os.Sys) (p : Path) := os.call sys (.list p) sys.entries
def os.read_session_json (sys : os.Sys) (p : Path) := os.call sys (.readMetadata p) (sys.read p)
def os.encode (sys : os.Sys) (f : ParkFile) := os.call sys .encode (sys.encoded f)
def os.dot (s : Str) := ok ("." ++ os.text s)
def os.dot_number (n : Std.U64) := ok ("." ++ toString n.val)
def os.decimal (n : Std.U64) := ok (toString n.val)

def core.result.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type}
    (x : core.result.IntoIter T) : Result (Option T × core.result.IntoIter T) :=
  ok (x, none)

def core.result.Result.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T E : Type}
    (x : core.result.Result T E) : Result (core.result.IntoIter T) :=
  Aeneas.Std.Result.ok (match x with | .Ok v => some v | .Err _ => none)

def os.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (entries : os.ReadDir) :
    Result (Option (core.result.Result os.Entry persist.Error) × os.ReadDir) :=
  match entries with
  | [] => ok (none, [])
  | none :: es => ok (some (.Err .Other), es)
  | some e :: es => ok (some (.Ok e), es)

@[trait_default]
def core.iter.traits.iterator.Iterator.flatten.default
    (_ : core.iter.traits.iterator.Iterator os.ReadDir (core.result.Result os.Entry persist.Error))
    (_ : core.iter.traits.collect.IntoIterator (core.result.Result os.Entry persist.Error)
      os.Entry (core.result.IntoIter os.Entry)) (entries : os.ReadDir) :=
  ok (entries.filterMap id)

def core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
    {I U A B : Type} (_ : core.iter.traits.iterator.Iterator I A)
    (_ : core.iter.traits.collect.IntoIterator A B U)
    (_ : core.iter.traits.iterator.Iterator U B)
    (entries : core.iter.adapters.flatten.Flatten I A B U) :=
  ok (entries.head?, entries.tail)

namespace Persist

def vector {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  .from (v.val.map f) (by simp)

def stored (r : statuscheck.proto.message.StatusRecord) : proto.message.StatusRecord :=
  let state : proto.message.ProgramState := match r.state with
    | .Idle => .Idle
    | .Working => .Working
    | .Done => .Done
    | .Blocked => .Blocked
    | .Error => .Error
  ⟨r.id, state, r.kind, r.app, r.title, r.msg, r.progress, r.updated_at, r.seen⟩

def item (c : Saved.proto.message.Command) : proto.message.Command :=
  ⟨c.start, c.output, c.end, c.exit⟩

def policy : entry.proto.message.SizePolicy → proto.message.SizePolicy
  | .Latest => .Latest
  | .Smallest => .Smallest
  | .Fixed => .Fixed

def captured (s : entry.proto.message.Session) : proto.message.Session :=
  let state : entry.proto.message.ProgramState → proto.message.ProgramState
    | .Idle => .Idle
    | .Working => .Working
    | .Done => .Done
    | .Blocked => .Blocked
    | .Error => .Error
  let status : proto.message.Status := match s.status with
    | .Running => .Running
    | .Exited => .Exited
    | .Restored => .Restored
  let onExit : proto.message.OnExit := match s.on_exit with
    | .Keep => .Keep
    | .Remove => .Remove
  let exit : entry.proto.message.Exit → proto.message.Exit
    | .Code n => .Code n
    | .Signal sig => .Signal sig
  let viewer (a : entry.proto.message.AttachmentInfo) : proto.message.AttachmentInfo :=
    ⟨a.channel, ⟨a.client.«name», a.client.version⟩, a.read_only,
      a.viewport.map (fun v => ⟨v.cols, v.rows⟩), a.since, a.last_input⟩
  let record (r : entry.proto.message.StatusRecord) : proto.message.StatusRecord :=
    ⟨r.id, state r.state, r.kind, r.app, r.title, r.msg, r.progress, r.updated_at, r.seen⟩
  ⟨s.id, s.label, status, s.argv, s.cwd, s.pid, s.cols, s.rows, s.title, s.pwd, onExit,
    s.created_at, s.exited_at, s.exit.map exit, s.offset, s.marker, vector viewer s.attachments,
    s.command.map (fun c => ⟨c.start, c.output, c.end, c.exit⟩), s.program_status.map (vector record),
    s.attention.map (fun a => ⟨state a.state, a.kind, a.app, a.msg, a.record⟩),
    ⟨policy s.size.policy, s.size.owner⟩⟩

end Persist

def os.Records.all (s : os.Records) := do
  let records ← statuscheck.Records.all s
  ok (Persist.vector Persist.stored records)

def os.Public.to_proto (s : os.Public) (inspect : Bool) := do
  let view ← entry.pages.Session.to_proto s inspect
  ok (Persist.captured view)

def os.Commands.all (s : os.Commands) := do
  let commands ← Saved.history.Commands.all s
  ok (Persist.vector Persist.item commands)

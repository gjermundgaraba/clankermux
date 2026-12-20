module
public import Life.Funs
public import Drain.Funs
public import Signals.Types
@[expose] public section
open Aeneas Aeneas.Std Result signals
noncomputable section
namespace signals

def I32.Insts.CoreConvertTryFromU32TryFromIntError.try_from (n : Std.U32) :
    Result (core.result.Result Std.I32 core.num.error.TryFromIntError) :=
  if h : n.val ≤ 2147483647 then
    ok (.Ok (IScalar.ofIntCore n.val (by scalar_tac)))
  else ok (.Err ())

def core.option.Option.and_then {T U F : Type} (f : core.ops.function.FnOnce F T (Option U))
    (x : Option T) (a : F) :=
  match x with
  | none => ok none
  | some v => f.call_once a v

def std.process.ExitStatus.Insts.StdOsUnixProcessExitStatusExt.signal
    (s : std.process.ExitStatus) := ok s.1

def std.process.ExitStatus.code (s : std.process.ExitStatus) := ok s.2

def os.bytes (s : Str) := (Slice.val s).map fun b => UInt8.ofNat b.val

def os.text (s : Str) := logcheck.payload (Slice.val s)

def alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def rustix.pid.Pid.Insts.CoreCmpPartialEqPid.eq (a b : Std.I32) := ok (a.val == b.val)

def rustix.pid.Pid.from_raw (p : Std.I32) : Result (Option Std.I32) :=
  if p.val < 0 then fail .panic else ok (if p.val = 0 then none else some p)

def P.Insts.CoreOpsFunctionFnOnceTupleI32OptionPid.call_once
    (f : Std.I32 → Result (Option Std.I32)) (n : Std.I32) := f n

def rustix.pid.Pid.as_raw_pid (p : Std.I32) := ok p

def rustix.signal.Signal.HUP := ok 1#i32
def rustix.signal.Signal.KILL := ok 9#i32
def rustix.signal.Signal.TERM := ok 15#i32
def rustix.signal.Signal.from_named_raw (n : Std.I32) :=
  ok (if 1 ≤ n.val ∧ n.val ≤ 31 then some n else none)

namespace os

def Registry.get (r : Registry) (id : Str) :
    Result (core.result.Result Session (proto.message.ErrorCode × String)) := do
  let entry ← r.state.get id
  match entry with
  | .Ok handle => ok (.Ok (r.locked handle.val))
  | .Err (.NoSuchSession, msg) => ok (.Err (.NoSuchSession, msg))
  | _ => fail .panic

def Session.running (s : Session) :
    Result (core.result.Result Live (proto.message.ErrorCode × String)) := do
  let active ← s.session.running
  match active with
  | .Ok _ => ok (.Ok ⟨s.pgid, s.slave⟩)
  | .Err (.NotRunning, msg) => ok (.Err (.NotRunning, msg))
  | _ => fail .panic

def wait (c : Child) := ok (c.after, { c with actions := c.actions ++ [Action.wait] })

def timeout (n : core.time.Duration) (c : Child) :=
  ok (c.during, { c with actions := c.actions ++ [Action.timeout n] })

def command (c : Child) (p sig : Std.I32) :=
  ok { c with actions := c.actions ++ [Action.command p sig] }

def strip (s pre : Str) : Result (Option Str) :=
  let rest : Str := Slice.from ((Slice.val s).drop (bytes pre).length)
    (by rw [List.length_drop]; exact (Nat.sub_le ..).trans (Slice.property s))
  ok (if (bytes pre).isPrefixOf (bytes s) then some rest else none)

def search {T F : Type} (f : core.ops.function.FnMut F T Bool) :
    List T → F → Result (Option T)
  | [], _ => ok none
  | x :: xs, a => do
    let (yes, b) ← f.call_mut a x
    if yes then ok (some x) else search f xs b

def find {F : Type} (f : core.ops.function.FnMut F (Str × Std.I32) Bool)
    (t : Slice (Str × Std.I32)) := search f t.val

def holders (os : Trace) (path : Str) := ok (Trace.holders os path)
def pids (os : Trace) := ok (Trace.pids os)

def issue (os : Trace) (p : Pending) : Result (core.result.Result Unit Unit × Trace) :=
  ok (if os.accept p then .Ok () else .Err (), { os with calls := os.calls ++ [p] })

def Pending.is_ok (p : Pending) : Result Effect := ok fun os => do
  let (r, next) ← issue os p
  let yes ← core.result.Result.is_ok r
  ok (yes, next)

def is_some_and {F : Type} (f : core.ops.function.FnOnce F Std.I32 Effect)
    (os : Trace) (p : Option Std.I32) (a : F) : Result (Bool × Trace) := do
  match p with
  | none => ok (false, os)
  | some pid => do
    let g ← f.call_once a pid
    g os

def group (p sig : Std.I32) : Result Pending := ok ⟨true, p.val, sig.val⟩
def process (p sig : Std.I32) : Result Pending := ok ⟨false, p.val, sig.val⟩

def decimal (n : Std.I32) := ok (toString n.val)
def owned (s : Str) := ok (text s)
def kill_process_group (os : Trace) (p sig : Std.I32) := issue os ⟨true, p.val, sig.val⟩
def getsid (os : Trace) (p : Std.I32) := ok (os.sid p)
def getpgid (os : Trace) (pid : Option Std.I32) : Result (core.result.Result Std.I32 Unit) :=
  match pid with
  | none => fail .panic
  | some p => ok ((os.pgid p).elim (.Err ()) .Ok)

end os

open alloc.vec

def Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from (n : Std.I32) :
    Result (core.result.Result Std.Usize Unit) :=
  if n.val < 0 then ok (.Err ()) else ok (.Ok (UScalar.ofNatCore n.val.toNat (by scalar_tac)))

namespace os

def vector {T : Type} (xs : List T) : Result (Vec T) :=
  if h : xs.length ≤ Std.Usize.max then ok (.from xs h) else fail .maximumSizeExceeded

def directory (proc : Proc) (s : Str) := ok ((proc s).getD [])
def Entries.flatten (es : Entries) := ok (es.filterMap id)
def Entry.file_name (e : Entry) := ok e.fileName
def Entry.path (e : Entry) := ok e.target
def Path.to_str (p : Path) := ok p
def Path.as_os_str (p : Path) : Result Str :=
  match p with
  | some s => ok s
  | none => fail .panic

def integer (s : Str) : Option Std.I32 := do
  let n ← match (text s).toList with
          | '+' :: cs => (String.ofList cs).toNat?.map Int.ofNat
          | _ => (text s).toInt?
  if h : -2147483648 ≤ n ∧ n < 2147483648 then some (IScalar.ofIntCore n (by scalar_tac)) else none

def parse (s : Str) : Result (core.result.Result Std.I32 Unit) :=
  ok ((integer s).elim (.Err ()) .Ok)

def filterMap {T U F : Type} (step : F → T → Result (Option U × F)) :
    List T → F → Result (List U)
  | [], _ => ok []
  | x :: xs, a => do
    let (head, b) ← step a x
    let tail ← filterMap step xs b
    ok (head.elim tail (· :: tail))

def Rows.filter_map {F : Type} (f : core.ops.function.FnMut F Entry (Option Std.I32))
    (rows : Rows) := filterMap f.call_mut rows

def Numbers.collect (nums : Numbers) := vector nums

def fds (v : View) (n : Std.I32) : Result (core.result.Result Fds Unit) :=
  ok ((v.files n).elim (.Err ()) .Ok)

def Fds.flatten (files : Fds) := ok (files.filterMap id)

def Files.any {F : Type} (f : core.ops.function.FnMut F Entry Bool) (files : Files)
    (a : F) : Result Bool := do
  let x ← search f files a
  ok x.isSome

def read_link (p : Path) : Result (core.result.Result Path Unit) :=
  ok (if p.isSome then .Ok p else .Err ())

def pid_size := ok 4#usize
def fd_size := ok 8#usize
def fill (b : Vec Std.I32) (capacity : Std.Usize) := alloc.vec.Vec.truncate alloc.alloc.Global b capacity

def capacity (v : View) (n : Std.I32) := ok (v.capacity n)
def load (v : View) (n : Std.I32) (size : Std.Usize) :=
  let (rows, got) := v.rows n
  ok (rows.take size.val, got)
def inspect (v : View) (n fd len : Std.I32) : Result (Std.I32 × Path) :=
  let (got, s) := v.inspect n fd len
  ok (got, some s)

def Descriptors.truncate (rows : Descriptors) (size : Std.Usize) := ok (rows.take size.val)
def Descriptors.iter (rows : Descriptors) := ok rows

def filtered {T F : Type} (f : core.ops.function.FnMut F T Bool) (xs : List T)
    (a : F) : Result (Vec T) := do
  let ys ← filterMap (fun b x => do
    let (keep, next) ← f.call_mut b x
    ok (if keep then some x else none, next)) xs a
  vector ys

def Descriptors.filter {F : Type} (f : core.ops.function.FnMut F Fd Bool)
    (rows : Descriptors) := filtered f (rows.map fun (n, k) => Fd.mk n k)

end os

def alloc.vec.Vec.retain {T : Type} (_ : Type) {F : Type} (f : core.ops.function.FnMut F T Bool)
    (v : Vec T) := os.filtered f v.val

end signals

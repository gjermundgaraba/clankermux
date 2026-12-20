module
public import Drain.Types
public import Marker.Funs
@[expose] public section

open Aeneas Aeneas.Std Result V2.OutputLog
namespace drain
scoped instance {α : Type} : Discriminant (Option α) Std.Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize
end drain

namespace drain.env

def io.Error.kind : io.Error → Result core.io.error.ErrorKind
  | .interrupted => ok .Interrupted
  | _ => ok .Other

def io.Error.raw_os_error : io.Error → Result (Option Std.I32)
  | .eio => ok (some 5#i32)
  | _ => ok none

def io.Error.timeout : Result io.Error := ok .failed

def Trace.yield_now (t : Trace) := ok { t with events := t.events ++ [Effect.yield] }
def Shared.take_events (_ : Shared) := ok ()
def Trace.emit_all (t : Trace) (_ : Unit) := ok { t with events := t.events ++ [Effect.emit] }
def Buffer.new (n : Std.Usize) : Result Buffer := ok ⟨n.val, []⟩
def Buffer.Insts.CoreOpsIndexIndexRangeToUsizeBytes.index
    (b : Buffer) (bound : core.ops.range.RangeTo Std.Usize) : Result Bytes :=
  let n := bound.end
  if n.val ≤ b.data.length then ok (b.data.take n.val) else fail .panic

def Source.readable (_ : Source) (t : Trace) :
    Result (core.result.Result Guard io.Error × Trace) :=
  match t.polls with
  | [] => fail .panic
  | p :: ps =>
    let ready := match p.source with
      | .failedReady => core.result.Result.Err io.Error.failed
      | v => .Ok v
    ok (ready, { t with polls := ps, pending := p.written })

def Guard.try_io (g : Guard) (b : Buffer) :
    Result (core.result.Result (core.result.Result Std.Usize io.Error) Unit × Guard × Buffer) :=
  match g with
  | .wouldBlock => ok (.Err (), g, b)
  | .interrupted => ok (.Ok (.Err .interrupted), g, b)
  | .eio => ok (.Ok (.Err .eio), g, b)
  | .fault => ok (.Ok (.Err .failed), g, b)
  | .eof => ok (.Ok (.Ok 0#usize), g, b)
  | .data first rest h =>
    let n := Std.Usize.ofNat (rest.length + 1) (by scalar_tac)
    if n.val ≤ b.capacity then ok (.Ok (.Ok n), g, { b with data := first :: rest })
    else fail .panic
  | .failedReady => fail .panic

def Shared.output (handle : Shared) (bytes : Bytes) (t : Trace) :=
  ok { t with events := t.events ++ [Effect.output handle.val bytes] }

def status (v : Bool) : core.result.Result Unit io.Error := if v then .Ok () else .Err .failed

def File.write_all (file : File) (bytes : Bytes) (t : Trace) :=
  ok (status t.pending, file, { t with events := t.events ++ [Effect.write bytes t.pending] })

def File.flush (file : File) (t : Trace) :=
  ok (status t.flushed, file, { t with events := t.events ++ [Effect.flush t.flushed] })

def Notify.expired (notified : Notify) (t : Trace) (deadline : core.time.Duration) :=
  ok (notified && (t.polls.head?.bind Poll.elapsedNs).any (· ≥ deadline))

end drain.env

def core.result.Result.map_or {T E U F : Type} (op : core.ops.function.FnOnce F T U)
    (r : core.result.Result T E) (d : U) (f : F) : Result U :=
  match r with
  | .Ok t => op.call_once f t
  | .Err _ => Aeneas.Std.Result.ok d

namespace drain

def P.Insts.CoreOpsFunctionFnOnceTupleStatusExit.call_once
    (f : env.Status → Result proto.message.Exit) (v : env.Status) := f v

namespace env

def Notify.new : Result Notify := ok false
def Notify.notify_one (_ : Notify) : Result Notify := ok true

def Joined.spawn (j : Joined) (_ : Source) (_ : Input) : Result (Writer × Joined) :=
  ok ((), { j with setup := j.setup ++ [Start.spawn] })

def Writer.abort (_ : Writer) (j : Joined) := ok { j with writer := j.writer ++ [Stop.abort] }
def Writer.join (_ : Writer) (j : Joined) := ok { j with writer := j.writer ++ [Stop.join] }

def Shared.clear_pid (handle : Shared) (j : Joined) := ok { j with cleared := some handle }
def Shared.managed (handle : Shared) (j : Joined) := ok { j with setup := j.setup ++ [Start.managed handle] }

def Child.wait (c : Child) : Result (core.result.Result Status Unit × Child) :=
  ok (match c.waited with | none => .Err () | some s => .Ok s, c)

def childExit : Status → proto.message.Exit
  | .Code c => .Code c
  | .Signal s => .Signal s

def supervise (child : Child) (_ : CancellationToken) := ok (childExit child.supervised)
def exit_of (status : Status) := ok (childExit status)

def handoff : proto.message.Exit → Status
  | .Code c => .Code c
  | .Signal s => .Signal s

def project (c : Completion) : logcheck.Completion :=
  ⟨handoff c.exit, c.offset, c.incomplete, c.unsaved⟩

def History.directory (h : History) : Result (Option History × (Option History → History)) :=
  ok (h.directoryPath.map fun _ => h, fun update => update.getD h)

def History.send_replace (h : History) (c : Option Completion) :=
  ok { h with calls := h.calls ++ [Call.send (c.map project)] }

def History.ended (h : History) (handle : Shared) (exit : proto.message.Exit) :=
  ok { h with calls := h.calls ++ [Call.ended handle (handoff exit)] }

def History.retire (h : History) (id : Str) :=
  ok { h with calls := h.calls ++ [Call.retire id] }

noncomputable def log.publish (h : History) (id : Str) (c : Completion) :
    Result (core.result.Result Unit Unit × History) := do
  match h.directoryPath with
  | none => fail .panic
  | some dir =>
    let r ← marker.publish dir id (project c)
    let outward := match r with
      | .Ok _ => core.result.Result.Ok ()
      | .Err _ => .Err ()
    ok (outward, { h with calls := h.calls ++ [Call.publish id (project c) r] })

end env
end drain

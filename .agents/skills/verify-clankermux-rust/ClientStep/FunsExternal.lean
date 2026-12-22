module
public import ClientStep.Types
public import FrameLayout.Funs
public import Gate.Funs
public import Wire.Funs
public import Plain.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace client_step

abbrev alloc.string.String.Insts.CoreCmpPartialEqStr.eq :=
  _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq
def alloc.string.String.Insts.CoreCmpPartialEqStr.ne (s : String) (t : Str) := do
  let same ← alloc.string.String.Insts.CoreCmpPartialEqStr.eq s t
  ok (!same)

def code : gate.proto.message.ErrorCode → proto.message.ErrorCode
  | .ProtocolError => .ProtocolError
  | .VersionMismatch => .VersionMismatch
  | .InvalidRequest => .InvalidRequest
  | .LimitExceeded => .LimitExceeded
  | .NoSuchSession => .NoSuchSession
  | .NoSuchAttachment => .NoSuchAttachment
  | .NotRunning => .NotRunning
  | .Running => .Running
  | .SignalFailed => .SignalFailed
  | .EngineMismatch => .EngineMismatch
  | .ChannelInUse => .ChannelInUse
  | .ReadOnly => .ReadOnly
  | .InputOverflow => .InputOverflow
  | .TooSlow => .TooSlow
  | .Cancelled => .Cancelled
  | .ScopeUnavailable => .ScopeUnavailable
  | .Internal => .Internal

def gateCode : proto.message.ErrorCode → gate.proto.message.ErrorCode
  | .ProtocolError => .ProtocolError
  | .VersionMismatch => .VersionMismatch
  | .InvalidRequest => .InvalidRequest
  | .LimitExceeded => .LimitExceeded
  | .NoSuchSession => .NoSuchSession
  | .NoSuchAttachment => .NoSuchAttachment
  | .NotRunning => .NotRunning
  | .Running => .Running
  | .SignalFailed => .SignalFailed
  | .EngineMismatch => .EngineMismatch
  | .ChannelInUse => .ChannelInUse
  | .ReadOnly => .ReadOnly
  | .InputOverflow => .InputOverflow
  | .TooSlow => .TooSlow
  | .Cancelled => .Cancelled
  | .ScopeUnavailable => .ScopeUnavailable
  | .Internal => .Internal

def keeps_attachment (c : proto.message.ErrorCode) : Result Bool :=
  gate.keeps_attachment (gateCode c)

def reason : delivery.proto.message.ClosedReason → proto.message.ClosedReason
  | .Closed => .Closed
  | .Removed => .Removed
  | .Stopping => .Stopping
  | .Detached => .Detached

abbrev Parsed (T : Type) := Result (core.result.Result T client_step.Error)

def Frame.gap (f : Frame) (d : Decode) : Parsed proto.message.Gap :=
  match d.gap f.payload with
  | .ok (first, last) => ok (.Ok ⟨first, last⟩)
  | .error why => ok (.Err (.Protocol why))

def Frame.closed (f : Frame) (d : Decode) : Parsed proto.message.Closed :=
  match d.closed f.payload with
  | .ok (kind, text) => ok (.Ok ⟨reason kind, text⟩)
  | .error why => ok (.Err (.Protocol why))

def Frame.errormessage (f : Frame) (d : Decode) : Parsed proto.message.ErrorMessage :=
  match d.error f.payload with
  | .ok (id, k, text) => ok (.Ok ⟨id, code k, text⟩)
  | .error why => ok (.Err (.Protocol why))

def observe {T U : Type} (seen : Calls T U) (action : T) (term : Option U)
    (session : Option proto.message.Session) : Result (Calls T U × Option U) :=
  ok (seen ++ [(action,term,session)],term)

def Console.attempt (out : Console) (e : Effect) :=
  let r := out.result out.done e
  ok (r, {out with done := out.done ++ [(e,r)]})

def Console.write_all (out : Console) (bytes : Slice Std.U8) :=
  out.attempt (.write bytes.val)

def Console.flush (out : Console) := out.attempt .flush

abbrev proto.frame.parse_output := _root_.proto.frame.parse_output
abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from := gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def Terminal.vt_write {H : Type} (t : Terminal H) (data : Slice Std.U8) :=
  ok {t with value := t.update t.value data.val, calls := t.calls ++ [Applied.write data.val]}

def Terminal.resize {H : Type} (t : Terminal H) (cols rows : Std.U16) (cw ch : Std.U32) :
    Result (core.result.Result Unit Unit × Terminal H) := do
  let (done, val) := t.size t.value cols rows cw ch
  ok ((if done then .Ok () else .Err ()),
      {t with value := val, calls := t.calls ++ [Applied.resize cols rows cw ch done]})

def Frame.resized (f : Frame) (answers : Decode) :
    Result (core.result.Result proto.message.Resized Error) :=
  match answers.resized f.payload with
  | .ok (seq,offset,cols,rows) => ok (.Ok ⟨seq,offset,cols,rows⟩)
  | .error msg => ok (.Err (.Protocol msg))

def Frame.exited (f : Frame) (answers : Decode) :
    Result (core.result.Result proto.message.Exited Error) :=
  match answers.exited f.payload with
  | .ok (seq,offset,exit) => ok (.Ok ⟨seq,offset,exit⟩)
  | .error msg => ok (.Err (.Protocol msg))

class Loan (T : Type) where
  mutable : Bool

instance (priority := low) ordinary {T : Type} : Loan T := ⟨false⟩
instance mutableTerminal {H : Type} : Loan (Terminal H) := ⟨true⟩

def borrow {A B : Type} (keep : Bool) (r : Result A) (back : A → B) :
    Result (if keep then A × (A → B) else A) :=
  match keep with
  | true => do let a ← r; ok (a,back)
  | false => r

def core.option.Option.ok_or_else {T E F : Type} [loan : Loan T]
    (op : core.ops.function.FnOnce F Unit E) (x : Option T) (err : F) :=
  borrow loan.mutable (_root_.core.option.Option.ok_or_else op x err)
    fun r => match r with | .Ok v => some v | .Err _ => none

def core.result.Result.Insts.CoreOpsTry.branch {T E : Type} [loan : Loan T] (x : core.result.Result T E) :=
  borrow loan.mutable (Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch x)
    fun flow => match flow with
    | .Continue v => core.result.Result.Ok v
    | .Break (.Err e) => core.result.Result.Err e
    | .Break (.Ok empty) => nomatch empty

instance : ByteWidth Frame := ⟨client.width⟩

def proto.frame.FrameType.Insts.CoreFmtDebug.fmt (_ : proto.frame.FrameType) := core.fmt.DebugUnit.fmt ()

def status (s : proto.message.Session) : Result proto.message.Status :=
  ok (match s.status with
    | .Running => .Running
    | .Exited => .Exited
    | .Restored => .Restored)
end client_step

namespace client_step

def Reader.called {H : Type} (r : Reader H) (request : Request) : Reader H :=
  {r with calls := r.calls ++ [request]}

def Decoder.push {H : Type} (d : Decoder H) (bytes : Slice Std.U8) (r : Reader H) :=
  ok (d,{r.called (.push bytes.val) with data := r.data ++ bytes.val})

def Decoder.ready_available {H : Type} (_ : Decoder H) (r : Reader H) :
    Result (Bool × Reader H) := do
  if room : r.data.length ≤ Std.Usize.max then
    let last ← snapshot.ready_end (Slice.from r.data room)
    ok (last.isSome,r.called .scan)
  else fail .panic

def Returned.after {H : Type} (out : Returned H) : Decoder H :=
  ⟨out.terminal,out.drain,out.finished,out.into⟩

def Decoder.ready {H : Type} (_ : Decoder H) (r : Reader H) :=
  let out := r.begin r.data
  ok (out.result,out.after,r.called .ready)

def Decoder.impl.drain {H : Type} (d : Decoder H) (r : Reader H) :
    Result (core.result.Result Unit Unit × Decoder H × Reader H) :=
  match d.terminal with
  | none => fail .panic
  | some t =>
    let out := r.append t r.data
    ok (out.result,out.after,r.called .drain)


def alloc.string.String.Insts.CoreCloneClone.clone_from (_ s : String) : Result String := ok s

def Factory.with_handler {H : Type} (f : Factory H) (h : H) :
    Result (core.result.Result (Decoder H) Unit × Factory H) :=
  let r : core.result.Result (Decoder H) Unit := match f.create h with
    | some d => core.result.Result.Ok ⟨d.terminal,d.drain,d.finished,d.into⟩
    | none => .Err ()
  ok (r,{f with calls := f.calls ++ [.create h]})

def Decoder.set_max_continuation_bytes {H : Type} (d : Decoder H) (limit : Std.Usize)
    (f : Factory H) :=
  let next := f.configure ⟨d.terminal,d.finished,d.into,d.drain⟩ limit
  ok (next.result,next.after,{f with calls := f.calls ++ [Setup.bound limit]})


def Connection.offer (_ : Connection) (channel : Std.U32) (request : proto.message.Open) :=
  ok (channel,request)

end client_step

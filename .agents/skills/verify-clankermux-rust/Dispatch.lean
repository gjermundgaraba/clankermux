import Operation
import V2.Dispatch

open Aeneas Aeneas.Std Result gate
open gate.proto.catalog (Call)
open V2.Dispatch

namespace Operation

variable {T : Type}

abbrev Reason := gate.proto.message.ErrorCode × String
abbrev Seen := Option (Option Std.I64 × Call × Argument)
abbrev Returned (T : Type) := core.result.Result (gate.Progression T) Reason × Seen × Bool

abbrev Delivery (T : Type) := core.result.Result T Reason

def report (source : V2.Dispatch.Origin) : Delivery T → Except Failure T
  | .Ok v => .ok v
  | .Err e => .error ⟨source, Admission.error e.1, e.2⟩

def reports (a : gate.Answers T) : (call : Call) → Except Failure (Body T (method call))
  | .Send _ | .Wait _ | .Stop _ | .Remove _ => report .handler a.status
  | .Subscribe _ | .List _ | .Follow _ => .ok ()
  | .Cancel _ => .ok a.cancelled
  | .Signal _ =>
    if a.known_signal.isSome then report .handler a.typed
    else .error ⟨.lookup, .invalidRequest, a.signal_error⟩
  | .Describe p =>
    match p.method with
    | none => .ok a.catalog
    | some _ => match a.description with
      | some value => .ok value
      | none => .error ⟨.lookup, .invalidRequest, a.method_error⟩
  | .Run _ | .Create _ | .Inspect _ | .End _ | .Label _ | .Resize _ | .Read _
  | .Tail _ | .Record _ | .Detach _ | .Ack _ => report .handler a.typed

def invoked (prior : Bool) (id : Std.I64) (a : gate.Answers T) (call : Call) : Seen :=
  match call with
  | .Signal _ => a.known_signal.map fun sig => (none, call, .Named sig)
  | .End _ => some (none, call, .Hup)
  | .Inspect _ => some (none, call, .Detail true)
  | .Read _ => some (none, call, .Borrowed)
  | .Subscribe _ => some (some id, call, .First (!prior))
  | _ => some (if receivesId (method call) then some id else none, call, .Direct)

def origin : Seen → V2.Dispatch.Origin
  | none | some (_, .Describe _, _) => .lookup
  | _ => .handler

def read (id : Std.I64) (x : Returned T) : Outcome T :=
  match x.1 with
  | .Err e => ⟨id.val, .reject ⟨origin x.2.1, Admission.error e.1, e.2⟩, x.2.2⟩
  | .Ok (.Reply key value) | .Ok (.RawReply key value) => ⟨key.val, .reply value, x.2.2⟩
  | .Ok (.Empty key) => ⟨key.val, .empty, x.2.2⟩
  | .Ok (.Page key) => ⟨key.val, .page, x.2.2⟩
  | .Ok (.Registered key first) => ⟨key.val, .subscribe first, x.2.2⟩
  | .Ok (.Later key) => ⟨key.val, .deferred, x.2.2⟩

theorem branches (prior : Bool) (id : Std.I64) (call : Call) (a : gate.Answers T) :
    ∃ out, gate.invoke none prior id call a = ok out ∧
      out.2.1 = invoked prior id a call ∧
      read id out = V2.Dispatch.invoke id.val (method call) prior a.installed (reports a call) := by
  cases call
  case' Describe p => rcases p with ⟨_|_⟩
  all_goals
    simp only [gate.invoke, gate.observe, gate.«using», bind_ok, invoked, receivesId, method, reports,
      V2.Dispatch.invoke, core.option.Option.ok_or_else,
      gate.invoke.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
      gate.invoke.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once]
    try exact ⟨_, rfl, rfl, rfl⟩
  case' Run | Create | Inspect | End | Label | Resize | Read | Tail | Record | Detach | Ack =>
    cases h : a.typed
  case' Send | Wait | Remove | Stop => cases h : a.status
  case' Signal => cases h : a.known_signal <;> cases t : a.typed
  case' some => cases h : a.description
  all_goals
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rfl
end Operation

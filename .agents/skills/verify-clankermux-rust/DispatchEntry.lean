import DispatchParse
open Aeneas Aeneas.Std Result gate
open V2.Dispatch
open gate.proto.catalog (Call)

namespace Operation

abbrev Operand := serde_json.value.Value
abbrev Rejected := Option (Std.I64 × Reason)

inductive Path (T : Type) where
  | denied (id : Std.I64) (code : gate.proto.message.ErrorCode)
  | unknown (params : Option Operand) (issue : Reason) (rejected : Rejected)
  | dispatched (params : Option Operand) (key : Std.I64) (call : Call)
      (out : Returned T) (rejected : Rejected)

variable {T : Type}

def accepted (c : gate.Connection) (r : Admission.Request) :=
  V2.Access.permits (Admission.authority c.access) (Admission.observed c)
    r.method (Admission.sessionField r.params)

def status (out : Returned T) : core.result.Result Unit Reason :=
  match out.1 with
  | .Ok _ => .Ok ()
  | .Err e => .Err e

def attempted (id : Std.I64) (out : Returned T) : Rejected :=
  match out.1 with
  | .Ok _ => none
  | .Err e => some (id, e)

def route (c : gate.Connection) (admitted : Admission.Outcome) (decode : Operand → Decoded)
    (handler : Call → gate.Answers T) : Result (Path T) := do
  match admitted with
  | .Err (key, code) => ok (.denied key code)
  | .Ok passed =>
    let parsed ← gate.interpret none passed (decode passed.params)
    match parsed.1 with
    | .Err (code, issue) =>
      let e := (code, issueText issue)
      let sent ← gate.reject_request passed (.Err e)
      ok (.unknown parsed.2 e sent)
    | .Ok (id, call) =>
      let out ← gate.invoke none c.subscribed id call (handler call)
      let sent ← gate.reject_request passed (status out)
      ok (.dispatched parsed.2 id call out sent)

def dispatch (c : gate.Connection) (r : Admission.Request) (decode : Operand → Decoded)
    (handler : Call → gate.Answers T) : Result (Path T) := do
  let admitted ← c.admit r
  route c admitted decode handler

def reflects (c : gate.Connection) (r : Admission.Request) (d : Decoded)
    (handler : Call → gate.Answers T) : Path T → Prop
  | .denied key code =>
    key = r.id ∧ code = .ReadOnly ∧ !accepted c r ∧ gate.denied_message = ok (toStr deniedMessage) ∧
      entry false r.method (fieldIssue d r.method) = .deny ⟨.access, Admission.error code, deniedMessage⟩
  | .unknown raw e sent =>
    accepted c r ∧ raw = some r.params ∧ sent = some (r.id, e) ∧
      entry true r.method (fieldIssue d r.method) = .deny ⟨.parse, Admission.error e.1, e.2⟩
  | .dispatched raw key call out sent =>
    let a := handler call
    accepted c r ∧ raw = some r.params ∧ key = r.id ∧ sent = attempted r.id out ∧
      entry true r.method (fieldIssue d r.method) = .call (method call) ∧
      (∃ p, (field d (method call)).answer = .Ok p ∧ call = (field d (method call)).select p) ∧
      gate.invoke none c.subscribed r.id call a = ok out ∧
      out.2.1 = invoked c.subscribed r.id a call ∧
      read r.id out = V2.Dispatch.invoke r.id.val (method call) c.subscribed a.installed (reports a call)

theorem path (c : gate.Connection) (r : Admission.Request) (bound : Admission.bounded c r)
    (decode : Operand → Decoded) (handler : Call → gate.Answers T) :
    ∃ route, dispatch c r decode handler = ok route ∧ reflects c r (decode r.params) handler route := by
  have allowed : c.admit r =
      ok (if accepted c r then .Ok r else .Err (r.id, .ReadOnly)) := by
    rw [gate.Connection.admit, Admission.permits c r bound.1 bound.2.1 bound.2.2, bind_ok]
    unfold accepted
    split <;> simp_all
  rw [dispatch, allowed, bind_ok, route.eq_def]
  cases allowed : accepted c r with
  | false => exact ⟨_, rfl, rfl, rfl, by simp [allowed], rfl, rfl⟩
  | true =>
    obtain ⟨answer, parsed, same⟩ := interpreted r bound.1 (decode r.params)
    simp only [ite_true, parsed, bind_ok]
    cases answer with
    | Err e =>
      rcases e with ⟨code, why⟩
      simp only
      rw [rejected, bind_ok]
      exact ⟨_, rfl, allowed, rfl, rfl, same⟩
    | Ok ticket =>
      rcases ticket with ⟨id, call⟩
      obtain ⟨rfl, tag, body⟩ := same
      obtain ⟨out, next, obs, model⟩ := branches c.subscribed r.id call (handler call)
      simp only
      rw [next, bind_ok, rejected, bind_ok]
      refine ⟨_, rfl, allowed, rfl, rfl, ?_, tag, body, next, obs, model⟩
      unfold attempted status
      cases out.1 <;> rfl
end Operation

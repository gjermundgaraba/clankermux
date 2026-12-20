import CodecInput
import CodecWriter
import DispatchClaims

open Aeneas Aeneas.Std Result
open gate.proto.catalog (Call)

namespace Codec

def cancel (es : Entries) (diagnostic : Failure → String) :
    Result (core.result.Result gate.proto.message.CancelParams String) :=
  project (fun p => ⟨p.id⟩) diagnostic (codec.cancel.read ⟨es,none⟩)

def describe (es : Entries) (diagnostic : Failure → String) :
    Result (core.result.Result gate.proto.catalog.DescribeParams String) :=
  project (fun p => ⟨p.method⟩) diagnostic (codec.describe.read ⟨es,none⟩)

def decode (es : Entries) (diagnostic : Failure → String) (d : gate.Decoded) :
    Result gate.Decoded := do
  let c ← cancel es diagnostic
  let q ← describe es diagnostic
  ok { d with cancel := c, describe := q }

theorem classified (es : Entries) (fields : V2.Param.Fields) (rep : Rep es fields)
    (fits : Fits es) (diagnostic : Failure → String) (d : gate.Decoded) :
    ∃ x, decode es diagnostic d = ok x ∧
      (match x.cancel with
      | .Ok p => V2.Param.cancel fields = some p.id.val
      | .Err _ => V2.Param.cancel fields = none) ∧
      (match x.describe with
      | .Ok p => V2.Param.describe fields = some p.method
      | .Err _ => V2.Param.describe fields = none) := by
  obtain ⟨c,hc,cv⟩ := projected (cancelSpec es fields rep fits)
    (fun p => (⟨p.id⟩ : gate.proto.message.CancelParams)) diagnostic (·.id.val) (fun _ => rfl)
  obtain ⟨q,hq,qv⟩ := projected (describeSpec es fields rep fits)
    (fun p => (⟨p.method⟩ : gate.proto.catalog.DescribeParams)) diagnostic (·.method) (fun _ => rfl)
  refine ⟨{d with cancel := c, describe := q}, ?_, by cases c <;> exact cv, by cases q <;> exact qv⟩
  rw [decode, cancel, describe, hc, bind_ok, hq, bind_ok]

def request (id : Std.I64) (m : V2.Method) (es : Entries) : Admission.Request :=
  ⟨id, m.name, operand es⟩

theorem malformed {T : Type} (c : gate.Connection) (r : Admission.Request) (bound : Admission.bounded c r)
    (allowed : Operation.accepted c r) (m : V2.Method) (known : V2.Method.parse r.method = some m)
    (x : gate.Decoded) (why : String) (bad : (Operation.field x m).parse = .Err why)
    (handle : Call → gate.Answers T) :
    let e : Operation.Reason := (.InvalidRequest, Operation.issueText (.Malformed why))
    Operation.dispatch c r (fun _ => x) handle =
      ok (.unknown (some r.params) e (some (r.id,e))) := by
  have admitted : c.admit r = ok (.Ok r) := by
    rw [gate.Connection.admit, Admission.permits c r bound.1 bound.2.1 bound.2.2, bind_ok]
    unfold Operation.accepted at allowed
    simp [allowed]
  have view : alloc.string.String.as_str r.method = ok (toStr r.method bound.1) := by
    simp only [alloc.string.String.as_str, dite_eq_left bound.1]
  simp [Operation.dispatch, admitted, Operation.route, gate.interpret, gate.object_data,
    view, Operation.parse r.method bound.1, known, bad,
    core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    gate.interpret.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeParseIssue.call_once,
    core.result.Result.map_err, Operation.rejected]

def badInput (m : V2.Method) (fs : V2.Param.Fields) : Prop :=
  (m = .cancel ∧ V2.Param.cancel fs = none) ∨
  (m = .describe ∧ V2.Param.describe fs = none)

theorem invalid {T : Type} (id : Std.I64) (m : V2.Method)
    (es : Entries) (fields : V2.Param.Fields) (rep : Rep es fields)
    (fits : Fits es) (bad : badInput m fields)
    (diagnostic : Failure → String) (d : gate.Decoded) (c : gate.Connection)
    (bound : Admission.bounded c (request id m es)) (allowed : Operation.accepted c (request id m es))
    (handle : Call → gate.Answers T) :
    ∃ x reason, decode es diagnostic d = ok x ∧
      let e : Operation.Reason := (.InvalidRequest, Operation.issueText (.Malformed reason))
      Operation.dispatch c (request id m es) (fun _ => x) handle =
        ok (.unknown (some (operand es)) e (some (id,e))) ∧
      errorAttempt id .InvalidRequest .InvalidRequest e.2 := by
  obtain ⟨x,read,hc,hq⟩ := classified es fields rep fits diagnostic d
  have failed : ∃ why, (Operation.field x m).parse = .Err why := by
    rcases bad with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · cases h : x.cancel <;> simp [h,hm] at hc
      rename_i why
      exact ⟨why,by simp [Operation.field, Operation.Field.parse, h]⟩
    · cases h : x.describe <;> simp [h,hm] at hq
      rename_i why
      exact ⟨why,by simp [Operation.field, Operation.Field.parse, h]⟩
  obtain ⟨why,whyBad⟩ := failed
  refine ⟨x, why, read, malformed c _ bound allowed m ((V2.Method.parse_iff _ _).mpr rfl)
    x why whyBad handle, rejectionWriter id .InvalidRequest .InvalidRequest rfl _⟩

theorem valid (r : Reply) : V2.Payload.result .send .cancel (encode r) := by
  change V2.Payload.Shape.accepts .send
    (.named "Cancelled" (.record true [⟨"cancelled", .required, .boolean⟩])) (encode r) = true
  simp [encode, V2.Payload.Shape.accepts, V2.Payload.Presence.accepts, V2.Payload.knownKeys]

def active (p : gate.PendingMap) (target : Std.I64) :=
  ((Ticket.state p).active target.val).isSome

def rejection (p : gate.PendingMap) (target : Std.I64) :
    Option (Std.I64 × gate.proto.message.ErrorCode) :=
  if active p target then some (target,.Cancelled) else none

theorem issued (id target : Std.I64) (es : Entries) (fields : V2.Param.Fields)
    (rep : Rep es fields) (fits : Fits es) (good : V2.Param.cancel fields = some target.val)
    (c : gate.Connection) (bound : Admission.bounded c (request id .cancel es))
    (allowed : Operation.accepted c (request id .cancel es))
    (p : gate.PendingMap) (diagnostic : Failure → String) (d : gate.Decoded)
    (a : gate.Answers Reply) (msg : String) :
    let r : Reply := ⟨active p target⟩
    let call := Call.Cancel ⟨target⟩
    ∃ x next out, decode es diagnostic d = ok x ∧
      gate.cancelling p id ⟨target⟩ = ok ((id,rejection p target,r),next) ∧
      (Ticket.cancelResult id.val (rejection p target) r, Ticket.state next) =
        V2.Pending.cancel (Ticket.state p) id.val target.val ∧
      Operation.dispatch c (request id .cancel es) (fun _ => x) (fun _ => {a with cancelled := r}) =
        ok (.dispatched (some (operand es)) id call out (Operation.attempted id out)) ∧
      out.2.1 = some (some id, call, .Direct) ∧
      Operation.read id out = ⟨id.val,.reply r,c.subscribed⟩ ∧
      Operation.immediateBody .cancel encode id.val (Operation.read id out).action ∧
      replyAttempt id r ∧
      (r.cancelled → errorAttempt target .Cancelled .Cancelled msg) := by
  intro r call
  obtain ⟨x,read,hc,_⟩ := classified es fields rep fits diagnostic d
  have parsed : (Operation.field x .cancel).parse = .Ok call := by
    cases h : x.cancel with
    | Err => simp [good,h] at hc
    | Ok q =>
      rcases q with ⟨i⟩
      have eq : i = target := IScalar.eq_of_val_eq (by symm; simpa [h,good] using hc)
      subst i
      simp [Operation.field, Operation.Field.parse, h, call]
  obtain ⟨next,run,_,same⟩ := Operation.cancel p c.subscribed id ⟨target⟩ a
  obtain ⟨out,ran,seen,model,body⟩ := Operation.issued c _ bound allowed .cancel
    ((V2.Method.parse_iff _ _).mpr rfl) (fun _ => x) call parsed
    (fun _ => {a with cancelled := r}) encode (valid r)
  exact ⟨x,next,out,read,run,same,ran,seen,model,body,replyWriter id r,
    fun _ => rejectionWriter target .Cancelled .Cancelled rfl msg⟩

end Codec

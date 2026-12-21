import Budget
import DispatchEntry
import V2.CallErrors

open Aeneas Aeneas.Std Result gate
open gate.proto.catalog (Call)
open V2.Dispatch

namespace Operation

variable {T : Type}

def conforms (m : V2.Method) {R : Type} (enc : R → V2.Json) :
    core.result.Result R Reason → Prop
  | .Err e => handlerFailure m (Admission.error e.1)
  | .Ok value => V2.Payload.result .send m (enc value)

private def statusEvidence (m : V2.Method) : core.result.Result Unit Reason → Prop
  | .Err e => handlerFailure m (Admission.error e.1)
  | .Ok _ => True

def handlerEvidence (enc : T → V2.Json) (a : gate.Answers T) (call : Call) : Prop :=
  let m := method call
  match call with
  | .Follow _ | .List _ | .Subscribe _ => True
  | .Send _ | .Wait _ | .Stop _ | .Remove _ => statusEvidence m a.status
  | .Cancel _ => V2.Payload.result .send m (enc a.cancelled)
  | .Signal _ => a.known_signal.isSome → conforms m enc a.typed
  | .Describe p =>
    match p.method with
    | none => V2.Payload.result .send m (enc a.catalog)
    | some _ => ∀ x ∈ a.description, V2.Payload.result .send m (enc x)
  | .Run _ | .Create _ | .Inspect _ | .End _ | .Label _ | .Resize _ | .Read _
  | .Tail _ | .Record _ | .Detach _ | .Ack _ => conforms m enc a.typed

def immediateBody (m : V2.Method) (enc : T → V2.Json) (id : Int) : Action T → Prop
  | .reject f =>
    (f.origin = .handler ∨ f.origin = .lookup) ∧ failureAt m f.origin f.code ∧
      advertised m id enc (.error f)
  | .reply r => advertised m id enc (.ok r)
  | .empty => V2.Payload.result .send m (.obj [])
  | .deferred => m = .wait ∨ m = .follow ∨ m = .send
  | .page => m = .list
  | .subscribe _ => m = .subscribe

private theorem handler (m : V2.Method) (enc : T → V2.Json) (id : Std.I64) (e : Reason)
    (source : handlerFailure m (Admission.error e.1)) :
    immediateBody m enc id.val (.reject ⟨.handler, Admission.error e.1, e.2⟩) := by
  refine ⟨Or.inl rfl, source, (failureAdvertised _ _ _ ?_).mpr ?_⟩
  · scalar_tac
  · by_contra missing
    have := (unlistedFailure m .handler _ source).mp missing
    simp at this

private theorem immediateCoverage (prior : Bool) (id : Std.I64) (call : Call) (a : gate.Answers T)
    (enc : T → V2.Json) (valid : handlerEvidence enc a call) :
    immediateBody (method call) enc id.val
      (V2.Dispatch.invoke id.val (method call) prior a.installed (reports a call)).action := by
  cases call
  case' Describe p => rcases p with ⟨_|_⟩
  case' some => cases h : a.description
  case' Signal => cases s : a.known_signal <;> cases h : a.typed
  case' Run | Create | Inspect | End | Label | Resize | Read | Tail | Record | Detach | Ack =>
    cases h : a.typed
  case' Send | Wait | Remove | Stop => cases h : a.status
  all_goals
    simp only [method, reports, handlerEvidence, *, Option.isSome, Bool.false_eq_true,
      ↓reduceIte, Option.mem_def, Option.some.injEq, report,
      conforms, statusEvidence, true_implies] at valid ⊢
    first
    | exact valid
    | exact valid _ rfl
    | apply handler; exact valid
    | rfl
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | refine ⟨Or.inr rfl, rfl, (failureAdvertised _ _ _ ?_).mpr ?_⟩
      · scalar_tac
      · exact List.Mem.head _
    | change V2.Payload.Shape.accepts .send (.named "Empty" (.record true [])) (.obj []) = true
      simp [V2.Payload.Shape.accepts, V2.Payload.knownKeys]

def listedAtEntry (m : V2.Method) (enc : T → V2.Json)
    (handler : Call → gate.Answers T) : Path T → Prop
  | .denied _ code => Admission.error code ∈ V2.Payload.advertisedErrors m ↔ m.minAccess ≠ .watch
  | .unknown _ e _ => Admission.error e.1 = .invalidRequest ∧
      Admission.error e.1 ∈ V2.Payload.advertisedErrors m
  | .dispatched _ key call out _ =>
    method call = m ∧ (read key out).id = key.val ∧
      (handlerEvidence enc (handler call) call → immediateBody m enc key.val (read key out).action)

theorem calls (c : gate.Connection) (r : Admission.Request) (bound : Admission.bounded c r)
    (m : V2.Method) (known : V2.Method.parse r.method = some m)
    (decode : Operand → Decoded) (handler : Call → gate.Answers T) (enc : T → V2.Json) :
    ∃ route, dispatch c r decode handler = ok route ∧ reflects c r (decode r.params) handler route ∧
      listedAtEntry m enc handler route := by
  obtain ⟨route, ran, reflected⟩ := path c r bound decode handler
  refine ⟨route, ran, reflected, ?_⟩
  cases route with
  | denied id code =>
    rw [reflected.2.1]
    simp only [listedAtEntry, Admission.error]
    cases m <;> decide
  | unknown params e sent =>
    have bad := reflected.2.2.2
    cases why : fieldIssue (decode r.params) r.method <;>
      simp [entry, known, why] at bad
    rw [listedAtEntry, ← bad.1]
    exact ⟨rfl, List.Mem.head _⟩
  | dispatched params key call out sent =>
    obtain ⟨_, _, rfl, _, admitted, _, _, _, routed⟩ := reflected
    have title := ((permitted _ _ _ _).mp admitted).2.1
    have same := Option.some.inj (((V2.Method.parse_iff _ _).mpr title.symm).symm.trans known)
    rw [listedAtEntry, routed, ← same]
    exact ⟨rfl, rfl, immediateCoverage c.subscribed r.id call (handler call) enc⟩

theorem issued {T : Type} (c : gate.Connection) (r : Admission.Request)
    (bound : Admission.bounded c r) (allowed : accepted c r)
    (m : V2.Method) (known : V2.Method.parse r.method = some m)
    (decode : Operand → Decoded) (call : Call)
    (parsed : (field (decode r.params) m).parse = .Ok call)
    (handler : Call → gate.Answers T) (enc : T → V2.Json)
    (evidence : handlerEvidence enc (handler call) call) :
    ∃ out, dispatch c r decode handler =
        ok (.dispatched (some r.params) r.id call out (attempted r.id out)) ∧
      out.2.1 = invoked c.subscribed r.id (handler call) call ∧
      read r.id out = invoke r.id.val (method call) c.subscribed
        (handler call).installed (reports (handler call) call) ∧
      immediateBody m enc r.id.val (read r.id out).action := by
  obtain ⟨route, ran, reflected, listed⟩ := calls c r bound m known decode handler enc
  cases route with
  | denied key code => simp [reflects, allowed] at reflected
  | unknown raw e sent =>
    simp [reflects, entry, fieldIssue, known, parsed] at reflected
  | dispatched raw key actual out sent =>
    obtain ⟨_, rfl, rfl, rfl, _, ⟨p, h, hp⟩, _, seen, model⟩ := reflected
    obtain ⟨tag, _, body⟩ := listed
    subst m
    rw [Field.parse, h] at parsed
    have same : actual = call := hp.trans (core.result.Result.Ok.inj parsed)
    subst actual
    exact ⟨out, ran, seen, model, body evidence⟩

def describeAction (p : gate.proto.catalog.DescribeParams) (a : gate.Answers T)
    (action : Action T) : Prop :=
  match p.method with
  | none => action = .reply a.catalog
  | some title => match V2.Payload.describe title with
    | none => action = .reject ⟨.lookup, .invalidRequest, a.method_error⟩
    | some names =>
      ∃ m body, V2.Method.parse title = some m ∧ a.description = some body ∧
        action = .reply body ∧
        ∀ n, n ∈ names ↔ ∃ s, (n, s) ∈ V2.Payload.methodDefs m

theorem describe (prior : Bool) (id : Std.I64) (p : gate.proto.catalog.DescribeParams)
    (a : gate.Answers T)
    (lookup : ∀ title ∈ p.method, a.description.isSome = (V2.Method.parse title).isSome) :
    ∃ out, gate.invoke none prior id (.Describe p) a = ok out ∧
      (read id out).id = id.val ∧ (read id out).subscribed = prior ∧
      describeAction p a (read id out).action := by
  obtain ⟨out, run, _, routed⟩ := branches prior id (.Describe p) a
  refine ⟨out, run, ?_⟩
  rw [routed]
  rcases p with ⟨_|title⟩
  · exact ⟨rfl, rfl, rfl⟩
  specialize lookup title rfl
  cases h : V2.Method.parse title with
  | none =>
    have missing : a.description = none := by simpa [h] using lookup
    have absent := (V2.Payload.unknownMethod title).mpr h
    simp only [describeAction, reports, missing, absent]
    exact ⟨rfl, rfl, rfl⟩
  | some m =>
    obtain ⟨body, present⟩ := Option.isSome_iff_exists.mp (by simpa [h] using lookup)
    obtain ⟨names, selected, defs⟩ := V2.Payload.describeExact m
    rw [(V2.Method.parse_iff _ _).mp h] at selected
    simp only [describeAction, reports, present, selected]
    refine ⟨rfl, rfl, m, body, h, rfl, rfl, ?_⟩
    simpa [V2.Payload.methodDefs] using defs


theorem replyCoverage (w : gate.Writer) (id : Std.I64) (m : V2.Method) (r : T)
    (enc : T → V2.Json) (shape : V2.Payload.result .send m (enc r))
    (encoded : Budget.Encoded w.reply (V2.Payload.replyObject id.val (enc r)).bytes)
    (fail : (V2.Payload.replyObject id.val (enc r)).bytes > w.max_frame.val →
      Budget.Encoded w.error (Budget.oversizeError id.val).bytes) :
    ∃ out result, gate.Writer.impl.reply w id r = ok out ∧
      Budget.disposition out = some (id.val, result) ∧
      (match result with
       | .ok x => V2.Payload.result .send m (enc x)
       | .error e => (V2.Payload.advertisedErrors m).contains e) =
        decide ((V2.Payload.replyObject id.val (enc r)).bytes ≤ w.max_frame.val ∨ listsSizeLimit m) := by
  obtain ⟨out, run, actual⟩ := Budget.reports w id r encoded fail
  refine ⟨out, _, run, actual, ?_⟩
  by_cases small : (V2.Payload.replyObject id.val (enc r)).bytes ≤ w.max_frame.val
  · simp [small, shape]
  · simp [small]
    cases m <;> decide

end Operation

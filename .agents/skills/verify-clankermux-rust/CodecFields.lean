import CodecInput
import CodecFlat
import DispatchParse

open Aeneas Aeneas.Std Result
open gate.proto.catalog (Call)
open gate.proto.message
open V2.Param

namespace Codec.Flat

def decode (es : Entries) (diagnostic : Failure → String) (seed : gate.Decoded) :
    Result gate.Decoded := do
  let map : codec.MapDeserializer := ⟨es,none⟩
  let target ← project (fun p => (⟨p.session⟩ : SessionParams)) diagnostic (codec.session.read map)
  let page ← project (fun p => (⟨p.after⟩ : ListParams)) diagnostic (codec.list.read map)
  let signal ← project (fun p => (⟨p.session,p.signal⟩ : SignalParams)) diagnostic (codec.signal.read map)
  let label ← project (fun p => (⟨p.session,p.label⟩ : LabelParams)) diagnostic (codec.label.read map)
  let sub ← project (fun p => (⟨p.after,p.incarnation⟩ : SubscribeParams)) diagnostic (codec.subscribe.read map)
  let drop ← project (fun p => (⟨p.session,p.channel,p.reason⟩ : DetachParams)) diagnostic (codec.detach.read map)
  let next ← project (fun p => (⟨p.session,p.after,p.timeout_ms,p.max_bytes⟩ : FollowParams))
    diagnostic (codec.follow.read map)
  ok {seed with
      stop := target, inspect := target, «end» := target, remove := target,
      list := page, signal := signal, label := label, subscribe := sub, detach := drop, follow := next}

def observe : Call → Option V2.Param.Flat
  | .Stop p | .Inspect p | .End p | .Remove p => some (.target p.session)
  | .List p => some (.page p.after)
  | .Signal p => some (.annotation (p.session,p.signal))
  | .Label p => some (.annotation (p.session,p.label))
  | .Subscribe p => some (.subscription (p.after.map UScalar.val,p.incarnation))
  | .Detach p => some (.detach (p.session,p.channel.val,p.reason))
  | .Follow p => some (.follow (p.session,p.after.val,p.timeout_ms.map UScalar.val,p.max_bytes.map UScalar.val))
  | _ => none

def agree (expected : Option V2.Param.Flat) : core.result.Result Call String → Prop
  | .Ok call => ∃ payload, expected = some payload ∧ observe call = some payload
  | .Err _ => expected = none

theorem decoded (es : Entries) (fs : Fields) (rep : Rep es fs) (fits : Fits es)
    (diagnostic : Failure → String) (seed : gate.Decoded) :
    ∃ d, decode es diagnostic seed = ok d ∧
      ∀ m ∈ flatMethods, agree (flat m fs) (Operation.field d m).parse := by
  obtain ⟨target,h1,v1⟩ := projected (sessionSpec es fs rep fits)
    (fun p => (⟨p.session⟩ : SessionParams)) diagnostic SessionParams.session (fun _ => rfl)
  obtain ⟨page,h2,v2⟩ := projected (listSpec es fs rep fits)
    (fun p => (⟨p.after⟩ : ListParams)) diagnostic ListParams.after (fun _ => rfl)
  obtain ⟨sig,h3,v3⟩ := projected (annotations es fs rep fits).1
    (fun p => (⟨p.session,p.signal⟩ : SignalParams)) diagnostic (fun p => (p.session,p.signal)) (fun _ => rfl)
  obtain ⟨label,h4,v4⟩ := projected (annotations es fs rep fits).2
    (fun p => (⟨p.session,p.label⟩ : LabelParams)) diagnostic (fun p => (p.session,p.label)) (fun _ => rfl)
  obtain ⟨sub,h5,v5⟩ := projected (subscribeSpec es fs rep fits)
    (fun p => (⟨p.after,p.incarnation⟩ : SubscribeParams)) diagnostic
    (fun p => (p.after.map UScalar.val,p.incarnation)) (fun _ => rfl)
  obtain ⟨drop,h6,v6⟩ := projected (detachSpec es fs rep fits)
    (fun p => (⟨p.session,p.channel,p.reason⟩ : DetachParams)) diagnostic
    (fun p => (p.session,p.channel.val,p.reason)) (fun _ => rfl)
  obtain ⟨next,h7,v7⟩ := projected (followSpec es fs rep fits)
    (fun p => (⟨p.session,p.after,p.timeout_ms,p.max_bytes⟩ : FollowParams)) diagnostic
    (fun p => (p.session,p.after.val,p.timeout_ms.map UScalar.val,p.max_bytes.map UScalar.val)) (fun _ => rfl)
  simp only [decode,h1,h2,h3,h4,h5,h6,h7,bind_ok]
  refine ⟨_,rfl,?_⟩
  intro m known
  simp only [flatMethods,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Operation.field,Operation.Field.parse,flat]
  · cases target <;> simp [agree,observe,v1]
  · cases target <;> simp [agree,observe,v1]
  · cases target <;> simp [agree,observe,v1]
  · cases target <;> simp [agree,observe,v1]
  · cases page <;> simp [agree,observe,v2]
  · cases sig <;> simp [agree,observe,v3]
  · cases label <;> simp [agree,observe,v4]
  · cases sub <;> simp [agree,observe,v5]
  · cases drop <;> simp [agree,observe,v6]
  · cases next <;> simp [agree,observe,v7]

theorem parsed (es : Entries) (fs : Fields) (rep : Rep es fs) (fits : Fits es)
    (diagnostic : Failure → String) (seed : gate.Decoded)
    (r : Admission.Request) (same : r.params = operand es)
    (bound : r.method.toByteArray.size ≤ Std.U32.max)
    (m : V2.Method) (title : r.method = m.name) (known : m ∈ flatMethods) :
    ∃ d out, decode es diagnostic seed = ok d ∧
      gate.parse_operation (toStr r.method bound) d = ok (some (Operation.field d m).parse) ∧
      gate.interpret none r d = ok (out, some (operand es)) ∧
      (match out with
       | .Ok (key, call) => key = r.id ∧ Operation.method call = m ∧
         (∃ p, (Operation.field d m).answer = .Ok p ∧ call = (Operation.field d m).select p) ∧
         ∃ payload, flat m fs = some payload ∧ observe call = some payload
       | .Err (code, issue) => code = .InvalidRequest ∧ flat m fs = none ∧
         ∃ e, (Operation.field d m).parse = .Err e ∧ issue = .Malformed e) := by
  obtain ⟨d,run,law⟩ := decoded es fs rep fits diagnostic seed
  have found := (V2.Method.parse_iff r.method m).mpr title.symm
  have parse := Operation.parse r.method bound d
  rw [found,Option.map_some] at parse
  have view : alloc.string.String.as_str r.method = ok (toStr r.method bound) := by
    simp only [alloc.string.String.as_str, dite_eq_left bound]
  specialize law m known
  cases h : (Operation.field d m).parse with
  | Ok call =>
    obtain ⟨tag,typed⟩ := Operation.selected d m call h
    rw [h] at law
    refine ⟨d,.Ok (r.id,call),run,parse,?_,rfl,tag,typed,law⟩
    simp [gate.interpret,gate.object_data,view,parse,h,same,core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err]
  | Err e =>
    rw [h] at law
    refine ⟨d,.Err (.InvalidRequest,.Malformed e),run,parse,?_,rfl,law,e,h,rfl⟩
    simp [gate.interpret,gate.object_data,view,parse,h,same,core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      gate.interpret.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeParseIssue.call_once]

end Codec.Flat

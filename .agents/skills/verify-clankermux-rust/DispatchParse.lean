import Dispatch
open Aeneas Aeneas.Std Result gate
open V2.Dispatch
open gate.proto.catalog (Call)

namespace Operation

abbrev Decoding := core.result.Result (Std.I64 × Call) (gate.proto.message.ErrorCode × ParseIssue)

def issueText : ParseIssue → String
  | .Unknown title => "unknown method " ++ title
  | .Malformed e => "bad params: " ++ e

def fieldIssue (d : Decoded) (s : String) : Option String := do
  let m ← V2.Method.parse s
  match (field d m).parse with
  | .Ok _ => none
  | .Err e => some e

def observedEntry (title : String) (id : Std.I64) (d : Decoded) (out : Decoding) : Prop :=
  match out with
  | .Err (code, why) => entry true title (fieldIssue d title) =
      .deny ⟨.parse, Admission.error code, issueText why⟩
  | .Ok (key, call) => key = id ∧ entry true title (fieldIssue d title) = .call (method call) ∧
      ∃ p, (field d (method call)).answer = .Ok p ∧ call = (field d (method call)).select p

theorem interpreted (r : Admission.Request) (n : r.method.toByteArray.size ≤ Std.U32.max)
    (d : Decoded) :
    ∃ out, gate.interpret none r d = ok (out, some r.params) ∧ observedEntry r.method r.id d out := by
  have view : alloc.string.String.as_str r.method = ok (toStr r.method n) := by
    simp only [alloc.string.String.as_str, dite_eq_left n]
  simp [gate.interpret, view, gate.object_data, parse r.method n]
  cases known : V2.Method.parse r.method with
  | none =>
    simp [core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      gate.interpret.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeParseIssue.call_once,
      observedEntry, entry, known, Admission.error, issueText]
  | some m =>
    cases typed : (field d m).parse with
    | Err e =>
      simp [core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        gate.interpret.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeParseIssue.call_once,
        core.result.Result.map_err, observedEntry, entry, fieldIssue, known, typed, Admission.error, issueText]
    | Ok call =>
      obtain ⟨tag, exactParams⟩ := selected d m call typed
      subst m
      simp [core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.map_err, observedEntry, entry, fieldIssue, known, typed, exactParams]

theorem rejected {E : Type} (r : Admission.Request) (result : core.result.Result Unit E) :
    gate.reject_request r result =
      ok (match result with | .Ok () => none | .Err e => some (r.id, e)) := by
  rcases result with (_|_) <;> rfl
end Operation

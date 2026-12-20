import PagesView
import Search
import V2.WaitArm
open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
namespace Wait

def condition (u : Until) : V2.Wait.Until :=
  ⟨u.exited, u.output.map (fun o => ⟨o.text, o.regex⟩),
    u.status.map (fun s => ⟨s.states.val.map Pages.program, s.record⟩),
    u.prompt, u.quiet_ms.map UScalar.val⟩

abbrev Compiler := List UInt8 → Option regex.regex.bytes.Regex

def invoke : core.ops.function.FnOnce Compiler Str
    (core.result.Result regex.regex.bytes.Regex regex.error.Error) where
  call_once compile text :=
    ok (match compile ((show Slice Std.U8 from text).val.map byte) with
    | some engine => .Ok engine
    | none => .Err (regex.error.Error.Syntax ""))

def represents (compile : Compiler) (f : Facts) (v : V2.Wait.Facts) : Prop :=
  f.exited = v.exited ∧ f.prompt = v.prompt ∧ f.quiet = v.quietMs.map (1000000 * ·) ∧
  f.status.map (fun s => V2.Wait.StatusCondition.mk (s.1.val.map Pages.program) s.2) = v.status ∧
  match f.output, v.output with
  | none, none => True
  | some (.Text xs), some (.literal ys) => xs.val.map byte = ys
  | some (.Regex engine), some (.regex pattern) => compile pattern.toUTF8.data.toList = some engine
  | _, _ => False

def validated (compile : Compiler)
    (out : core.result.Result Facts (ErrorCode × String)) (spec : Except V2.ErrorCode V2.Wait.Facts) : Prop :=
  match out, spec with
  | .Ok f, .ok v => represents compile f v
  | .Err (.InvalidRequest, _), .error .invalidRequest => True
  | _, _ => False

def validInput (u : Until) : Prop :=
  ∀ o ∈ u.output, ∀ s ∈ [o.text, o.regex], ∀ text ∈ s, text.toByteArray.size ≤ Std.U32.max

def Validates (compile : Compiler) (u : Until) : Prop :=
  ∃ out, Facts.new invoke u compile = ok out ∧
    validated compile out (V2.Wait.validate (fun re => (compile re.toUTF8.data.toList).isSome) (condition u))

theorem utf8 (s : String) (fits : s.toByteArray.size ≤ Std.U32.max) :
    (show Slice Std.U8 from toStr s fits).val.map byte = s.toByteArray.data.toList := by
  simp only [toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def]
  change List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ = _
  simp

theorem intoBytes (s : String) (fits : s.toByteArray.size ≤ Std.U32.max) :
    ∃ v, alloc.string.String.into_bytes s = ok v ∧ v.val.map byte = s.toUTF8.data.toList := by
  refine ⟨⟨toStr s fits⟩, ?_, ?_⟩
  · simp only [alloc.string.String.into_bytes, dite_eq_left fits]
  · simpa only [alloc.vec.Vec.val, String.toUTF8] using utf8 s fits

theorem invokes (compile : Compiler) (s : String) (fits : s.toByteArray.size ≤ Std.U32.max) :
    ∃ text, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok text ∧
      invoke.call_once compile text = ok (match compile s.toByteArray.data.toList with
          | none => .Err (regex.error.Error.Syntax "")
          | some engine => .Ok engine) := by
  refine ⟨toStr s fits, ?_, ?_⟩
  · simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
      dite_eq_left fits]
  · simp only [invoke, utf8]
    cases compile s.toByteArray.data.toList <;> rfl

attribute [local simp]
  Facts.new
  Facts.new.closure.Insts.CoreOpsFunctionFnTupleStringPairErrorCodeString.call
  Facts.new.closure_1.Insts.CoreOpsFunctionFnPairShared1StrOptionBoolResultBoolPairErrorCodeString.call
  core.convert.IntoFrom.into
  alloc.string.String.Insts.CoreConvertFromShared0Str.from
  core.result.Result.Insts.CoreOpsTry.branch
  core.option.Option.map
  _root_.Aeneas.Std.core.option.Option.is_none
  core.fmt.rt.Argument.new_display
  core.fmt.Arguments.new
  alloc.fmt.format
  entry.core.hint.must_use
  core.fmt.rt.Argument
  core.fmt.Arguments
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame.from
  P.Insts.CoreOpsFunctionFnOnceTupleU64Duration.call_once
  core.time.Duration.from_millis
  Validates
  validated
  represents
  condition
  V2.Wait.validate
  alloc.vec.Vec.is_empty
  alloc.string.String.is_empty
  Facts.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once

set_option maxHeartbeats 6000000 in
theorem validate (compile : Compiler) (u : Until) (fits : validInput u) :
    Validates compile u := by
  obtain ⟨x, out, s, p, q⟩ := u
  rcases out with _|⟨(_|t), (_|re)⟩
  · rcases x with _|(_|_) <;> rcases p with _|(_|_) <;> cases q <;> cases s <;>
      simp <;> (try split_ifs) <;> first | trivial | exact ⟨_, rfl, by trivial⟩
  · exact ⟨.Err (.InvalidRequest, ""), by simp, by trivial⟩
  · obtain ⟨text, mk, result⟩ := invokes compile re
      (fits ⟨none, some re⟩ rfl (some re) (by simp) re rfl)
    cases compiled : compile re.toByteArray.data.toList <;>
      rcases x with _|(_|_) <;> rcases p with _|(_|_) <;> cases q <;> cases s <;>
      simp [mk, result, compiled] <;> (try split_ifs) <;>
      first | trivial | exact ⟨_, rfl, by trivial⟩
  · obtain ⟨v, mk, bytes⟩ := intoBytes t
      (fits ⟨some t, none⟩ rfl (some t) (by simp) t rfl)
    rcases x with _|(_|_) <;> rcases p with _|(_|_) <;> cases q <;> cases s <;>
      simp [mk] <;> split_ifs <;> first | trivial | exact ⟨_, rfl, by trivial⟩
  · exact ⟨.Err (.InvalidRequest, ""), by simp, by trivial⟩

end Wait

import Codec.Funs
import Num.Funs
import V2.Param

open Aeneas Aeneas.Std Result serde_json.number

namespace JsonNumber

inductive represents : V2.Json → Number → Prop where
  | pos (n : Std.U64) : represents (.int n.val) ⟨.PosInt n⟩
  | neg (n : Std.I64) (h : n.val < 0) : represents (.int n.val) ⟨.NegInt n⟩
  | decimal (bits : UInt64) (s : String) (h : V2.decimalToken s) :
      represents (.decimal s h) ⟨.Float bits⟩
  | outside (bits : UInt64) (i : Int) (h : i < -(2^63) ∨ 2^64 ≤ i) :
      represents (.int i) ⟨.Float bits⟩

theorem observe (n : Number) (j : V2.Json) (rep : represents j n) :
    ∃ i u, n.as_i64 = ok i ∧ n.as_u64 = ok u ∧
      i.map IScalar.val = j.i64? ∧ u.map UScalar.val = j.u64? := by
  cases rep with
  | pos n =>
    have uval : V2.Json.u64? (.int n.val) = some n.val :=
      (V2.Json.unsignedId ..).mpr (by scalar_tac)
    have mx : IScalar.hcast .U64 core.num.I64.MAX = 9223372036854775807#u64 := by decide +kernel
    simp only [Number.as_i64, Number.as_u64, lift, bind_ok, uval, mx]
    split
    · refine ⟨_, _, rfl, rfl, ?_, rfl⟩
      symm
      apply (V2.Json.signedId ..).mpr
      have c := UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)
      simp only [lift, WP.spec_ok] at c
      exact ⟨by scalar_tac, by scalar_tac, c⟩
    · refine ⟨_, _, rfl, rfl, ?_, rfl⟩
      simp [V2.Json.i64?]
      scalar_tac
  | neg n h =>
    refine ⟨some n, none, rfl, rfl, ?_, ?_⟩
    · exact ((V2.Json.signedId ..).mpr (by scalar_tac)).symm
    · simp [V2.Json.u64?]; omega
  | decimal => exact ⟨none, none, rfl, rfl, rfl, rfl⟩
  | outside bits i h =>
    refine ⟨none, none, rfl, rfl, ?_, ?_⟩ <;> simp [V2.Json.u64?, V2.Json.i64?] <;> omega

end JsonNumber

namespace Member

def input (n : Number) : codec.Value :=
  .Number ⟨match n.n with
    | .PosInt u => .PosInt u
    | .NegInt i => .NegInt i
    | .Float f => .Float f⟩

def outcome {T : Type} : Option T → core.result.Result T codec.Failure
  | none => .Err .Invalid
  | some v => .Ok v

theorem number (n : Number) (j : V2.Json) (rep : JsonNumber.represents j n) :
    ∃ i u, codec.I64.Insts.CodecMember.decode (input n) = ok (outcome i) ∧
      codec.U64.Insts.CodecMember.decode (input n) = ok (outcome u) ∧
      i.map IScalar.val = j.i64? ∧ u.map UScalar.val = j.u64? := by
  obtain ⟨i,u,si,su,hi,hu⟩ := JsonNumber.observe n j rep
  refine ⟨i,u,?_,?_,hi,hu⟩
  · cases n with | mk n =>
    cases n with
    | PosInt x =>
      have mx : IScalar.hcast .U64 core.num.I64.MAX = 9223372036854775807#u64 := by decide +kernel
      simp only [Number.as_i64, lift, bind_ok, mx] at si
      simp only [input, codec.I64.Insts.CodecMember.decode, codec.read_i64.number,
        codec.read_i64.visit_u64, codec.I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from]
      split at si <;> split <;> try scalar_tac
      all_goals simp at si; subst i; simp [lift, outcome, core.result.Result.map_err,
        codec.read_i64.visit_u64.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once]
    | NegInt | Float => simp [Number.as_i64] at si; subst i; rfl
  · cases rep with
    | neg x h =>
      simp [Number.as_u64] at su
      subst u
      simp [input, codec.U64.Insts.CodecMember.decode, codec.read_u64.number,
        codec.read_u64.visit_i64, outcome, show ¬ (0#i64 ≤ x) from by scalar_tac]
    | _ => simp [Number.as_u64] at su; subst u; rfl

end Member

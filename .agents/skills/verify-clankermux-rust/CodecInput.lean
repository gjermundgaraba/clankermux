import CodecMember
import CallErrors

open Aeneas Aeneas.Std Result

namespace Codec

private def atom : Atom → Operation.Operand
  | .Number ⟨.PosInt n⟩ => .integer n.val
  | .Number ⟨.NegInt i⟩ => .integer i.val
  | .String s => .text s
  | _ => .other

def operand (es : Entries) : Operation.Operand :=
  .object fun k =>
    let key := String.fromUTF8Lossy ⟨((Slice.val k).map (fun b => UInt8.ofNat b.val)).toArray⟩
    (es.lookup key).map atom

theorem session (es : Entries) (fields : V2.Param.Fields) (rep : Rep es fields) :
    Admission.sessionField (operand es) =
      ((V2.Json.obj fields).member? "session").bind V2.Json.string? := by
  have key := Rendezvous.bytesRoundtrip "session" (by simp [U32.max_eq]; decide +kernel)
  unfold gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from at key
  simp only [Result.ok.injEq] at key
  simp only [operand, Admission.sessionField, key, V2.Json.member?]
  induction es generalizing fields with
  | nil => cases rep; rfl
  | cons p es ih =>
    rcases p with ⟨k,v⟩
    obtain ⟨j,js,rfl,hv,more⟩ := cons rep
    by_cases h : k = "session"
    · subst k
      simp only [List.lookup_cons, beq_self_eq_true, Option.map_some, Option.bind_some]
      cases hv with
      | number hn => cases hn <;> rfl
      | _ => rfl
    · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih js more

def project {A B : Type} (convert : A → B) (diagnostic : Failure → String)
    (result : Result (core.result.Result A Failure)) : Result (core.result.Result B String) := do
  let answer ← result
  match answer with
  | .Ok p => ok (.Ok (convert p))
  | .Err e => ok (.Err (diagnostic e))

theorem projected {A B C : Type} {observe : A → C} {spec : Option C}
    {result : Result (core.result.Result A Failure)} (checked : Checks observe spec result)
    (convert : A → B) (diagnostic : Failure → String)
    (view : B → C) (same : ∀ x, observe x = view (convert x)) :
    ∃ answer, project convert diagnostic result = ok answer ∧
      (match answer with
      | .Ok p => spec = some (view p)
      | .Err _ => spec = none) := by
  obtain ⟨r,rfl,h⟩ := checked
  cases r with
  | Ok p => exact ⟨.Ok (convert p),by simp [project],h.trans (congrArg some (same p))⟩
  | Err e => exact ⟨.Err (diagnostic e),by simp [project],h⟩

end Codec

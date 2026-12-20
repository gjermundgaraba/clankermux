import CodecMember
import V2.ParamFlat

open Aeneas Aeneas.Std Result codec
open V2.Param

namespace Codec

abbrev Visit (S A : Type) :=
  Result (ControlFlow (MapDeserializer × S) (core.result.Result A Failure))

def finished {S A B : Type} (view : A → B) (expected : Option B) (r : Visit S A) :=
  ∃ out, r = ok out ∧ match out with
  | .done (.Ok a) => expected = some (view a)
  | .done (.Err _) => expected = none
  | _ => False

def advances {S A B : Type} (es : Entries) (expected : Option B) (next : S → Option B)
    (r : Visit S A) :=
  ∃ out, r = ok out ∧ match out with
  | .cont (⟨rest,none⟩,s) => rest = es ∧ expected = next s
  | .done (.Err _) => expected = none
  | _ => False

theorem visitor {S A B : Type} (view : A → B) (model : Fields → S → Option B)
    (body : MapDeserializer × S → Visit S A)
    (finish : ∀ x, finished view (model [] x) (body (⟨[],none⟩,x)))
    (step : ∀ k v es, Fits ((k,v)::es) → ∀ j, Represents v j → ∀ js x,
      advances es (model ((k,j)::js) x) (model js) (body (⟨(k,v)::es,none⟩,x)))
    (es : Entries) (fs : Fields) (rep : Rep es fs) (fits : Fits es) (x : S) :
    Checks view (model fs x) (loop body (⟨es,none⟩,x)) := by
  induction es generalizing fs x with
  | nil =>
    cases rep
    rw [loop.eq_1]
    obtain ⟨out,read,h⟩ := finish x
    rw [read,bind_ok]
    match out with
    | .done (.Ok a) => exact ⟨.Ok a,rfl,h⟩
    | .done (.Err e) => exact ⟨.Err e,rfl,h⟩
    | .cont _ => contradiction
  | cons p es ih =>
    rcases p with ⟨k,v⟩
    obtain ⟨j,js,rfl,hv,more⟩ := cons rep
    rw [loop.eq_1]
    obtain ⟨out,read,h⟩ := step k v es fits j hv js x
    rw [read,bind_ok]
    match out with
    | .done (.Err e) => exact ⟨.Err e,rfl,h⟩
    | .cont (⟨_,none⟩,y) =>
      obtain ⟨rfl,same⟩ := h
      rw [same]
      exact ih js more (rest fits) y
    | .cont (⟨_,some _⟩,_) | .done (.Ok _) => contradiction

theorem optionalUnsigned {v j} (rep : Represents v j) :
    ∃ n, codec.core.option.Option.Insts.CodecMember.decode U64.Insts.CodecMember v =
      ok (Member.outcome n) ∧ n.map (Option.map UScalar.val) = maybe V2.Json.u64? j := by
  obtain ⟨n,read,same⟩ := unsigned rep
  refine ⟨_,optional rep _ _ read,?_⟩
  cases j <;> simp [maybe,V2.Param.optional,← same]

end Codec

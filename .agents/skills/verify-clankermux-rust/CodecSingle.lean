import CodecMember

open Aeneas Aeneas.Std Result codec

namespace Codec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  codec.P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once
  codec.core.option.Option.Some.constructor
  codec.unknown codec.duplicate codec.missing codec.step

theorem cancelKey {k v es} (fits : Fits ((k,v)::es)) :
    codec.cancel.next_key ⟨(k,v)::es, none⟩ =
      ok ((if k = "id" then .Ok (some .field0) else .Err .Unknown), ⟨es, some v⟩) := by
  simp [codec.cancel.next_key, firstKey fits, codec.cancel.visit_str,
    Str.Insts.CoreCmpPartialEqStr.eq, RustString.toStr_inj]
  split <;> simp

theorem describeKey {k v es} (fits : Fits ((k,v)::es)) :
    codec.describe.next_key ⟨(k,v)::es, none⟩ =
      ok ((if k = "method" then .Ok (some .field0) else .Err .Unknown), ⟨es, some v⟩) := by
  simp [codec.describe.next_key, firstKey fits, codec.describe.visit_str,
    Str.Insts.CoreCmpPartialEqStr.eq, RustString.toStr_inj]
  split <;> simp

private def advance {A P : Type} (key k : String) (es : Entries) (seen parsed : Option A) :
    ControlFlow (MapDeserializer × Option A) (core.result.Result P Failure) :=
  if k ≠ key then .done (.Err .Unknown)
  else if seen.isSome then .done (.Err .Duplicate)
  else match parsed with
    | none => .done (.Err .Invalid)
    | some x => .cont (⟨es,none⟩,some x)

private theorem single {A P B : Type} (key : String) (absent : Option A) (get : V2.Json → Option B)
    (pack : A → P) (view : P → B)
    (body : MapDeserializer → Option A →
      Result (ControlFlow (MapDeserializer × Option A) (core.result.Result P Failure)))
    (finish : ∀ x, body ⟨[],none⟩ x = ok (.done (match x.or absent with
      | none => .Err .Missing | some a => .Ok (pack a))))
    (step : ∀ k v es x, Fits ((k,v)::es) → ∀ j, Represents v j →
      ∃ i, i.map (view ∘ pack) = get j ∧ body ⟨(k,v)::es,none⟩ x = ok (advance key k es x i))
    (es : Entries) (fs : V2.Param.Fields) (rep : Rep es fs) (fits : Fits es) :
    Checks view (V2.Param.single key (absent.map (view ∘ pack)) get fs)
      (loop (fun x => body x.1 x.2) (⟨es,none⟩,none)) := by
  unfold Checks
  rw [loop.eq_1]
  cases es with
  | nil =>
    cases rep
    cases absent <;> simp [finish,V2.Param.single]
  | cons p es =>
    rcases p with ⟨k,v⟩
    obtain ⟨j,js,rfl,hv,tail⟩ := cons rep
    obtain ⟨i,same,read⟩ := step k v es none fits j hv
    by_cases h : k = key
    · subst k
      cases i with
      | none =>
        refine ⟨.Err .Invalid, ?_, ?_⟩
        · simp [read, advance]
        · cases js <;> simp [V2.Param.single, ← same]
      | some i =>
        simp [read, advance]
        rw [loop.eq_1]
        cases es with
        | nil =>
          cases tail
          refine ⟨.Ok (pack i), ?_, ?_⟩
          · simp [finish]
          · simp [V2.Param.single, ← same]
        | cons q rest =>
          rcases q with ⟨t,w⟩
          obtain ⟨a,more,rfl,hw,_⟩ := cons tail
          obtain ⟨_,_,next⟩ := step t w rest (some i) (Codec.rest fits) a hw
          refine ⟨.Err (if t = key then .Duplicate else .Unknown), ?_, rfl⟩
          simp only [next,bind_ok]
          by_cases h : t = key <;> simp [advance,h]
    · refine ⟨.Err .Unknown, ?_, ?_⟩
      · simp [read,advance,h]
      · cases js <;> simp [V2.Param.single,h]

theorem cancelSpec (es : Entries) (fs : V2.Param.Fields) (rep : Rep es fs) (fits : Fits es) :
    Checks (fun p => p.id.val) (V2.Param.cancel fs) (codec.cancel.read ⟨es,none⟩) := by
  refine single "id" none V2.Json.i64? CancelParams.mk (fun p => p.id.val)
    cancel.read_loop.body ?_ ?_ es fs rep fits
  · intro x
    cases x <;> simp [cancel.read_loop.body, cancel.next_key]
  · intro k v rest x bound j hv
    obtain ⟨i,read,same⟩ := signed hv
    refine ⟨i,same,?_⟩
    simp only [cancel.read_loop.body, cancelKey bound]
    cases x <;> cases i <;> by_cases h : k = "id" <;>
      simp [h, advance, MapDeserializer.next_value,
        read, Member.outcome]

private theorem nullableRead {v j} (rep : Represents v j) :
    codec.core.option.Option.Insts.CodecMember.decode
      codec.alloc.string.String.Insts.CodecMember v =
        ok (Member.outcome (V2.Param.method j)) := by
  rw [optional rep _ _ (text rep)]
  cases j <;> rfl

theorem describeSpec (es : Entries) (fs : V2.Param.Fields) (rep : Rep es fs) (fits : Fits es) :
    Checks DescribeParams.method (V2.Param.describe fs) (codec.describe.read ⟨es,none⟩) := by
  refine single "method" (some none) V2.Param.method DescribeParams.mk DescribeParams.method
    describe.read_loop.body ?_ ?_ es fs rep fits
  · intro x
    cases x <;> simp [describe.read_loop.body, describe.next_key,
      codec.core.option.Option.Insts.CoreDefaultDefault.default]
  · intro k v rest x bound j hv
    refine ⟨V2.Param.method j,by cases V2.Param.method j <;> rfl,?_⟩
    simp only [describe.read_loop.body, describeKey bound]
    cases x <;> by_cases h : k = "method" <;>
      simp [h, advance, MapDeserializer.next_value, nullableRead hv]
    cases V2.Param.method j <;> simp [Member.outcome]

end Codec

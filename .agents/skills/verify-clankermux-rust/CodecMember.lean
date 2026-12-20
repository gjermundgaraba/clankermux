import CodecNumber

open Aeneas Aeneas.Std Result
namespace Codec

abbrev Atom := codec.Value
abbrev Failure := codec.Failure
abbrev Entries := List (String × Atom)

inductive Represents : Atom → V2.Json → Prop where
  | number {n j} (h : JsonNumber.represents j n) : Represents (Member.input n) j
  | null : Represents .Null .null
  | text (s : String) : Represents (.String s) (.str s)
  | flag (b : Bool) : Represents .Other (.bool b)
  | array (items : List V2.Json) : Represents .Other (.arr items)
  | object (xs : V2.Param.Fields) : Represents .Other (.obj xs)

def Rep : Entries → V2.Param.Fields → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ Represents p.2 q.2

def Fits (es : Entries) := ∀ k v, (k,v) ∈ es → k.toByteArray.size ≤ Std.U32.max

theorem cons {k v es fs} (rep : Rep ((k,v)::es) fs) :
    ∃ j js, fs = (k,j)::js ∧ Represents v j ∧ Rep es js := by
  cases rep with
  | cons h tail =>
    rcases h with ⟨eq, hv⟩
    exact ⟨_, _, by simp only at eq; rw [eq], hv, tail⟩

theorem signed {v j} (rep : Represents v j) :
    ∃ i, codec.I64.Insts.CodecMember.decode v = ok (Member.outcome i) ∧
      i.map IScalar.val = j.i64? := by
  cases rep with
  | number h =>
    obtain ⟨i, _, read, _, same, _⟩ := Member.number _ _ h
    exact ⟨i,read,same⟩
  | _ => exact ⟨none, rfl, rfl⟩

theorem unsigned {v j} (rep : Represents v j) :
    ∃ i, codec.U64.Insts.CodecMember.decode v = ok (Member.outcome i) ∧
      i.map UScalar.val = j.u64? := by
  cases rep with
  | number h =>
    obtain ⟨_, i, _, read, _, same⟩ := Member.number _ _ h
    exact ⟨i,read,same⟩
  | _ => exact ⟨none, rfl, rfl⟩

theorem text {v j} (rep : Represents v j) :
    codec.alloc.string.String.Insts.CodecMember.decode v = ok (Member.outcome j.string?) := by
  cases rep with
  | number h => cases h <;> rfl
  | _ => rfl

theorem optional {v j} (rep : Represents v j) {T : Type} (m : codec.Member T)
    (a : Option T) (read : m.decode v = ok (Member.outcome a)) :
    codec.core.option.Option.Insts.CodecMember.decode m v =
      ok (Member.outcome (V2.Param.optional j a)) := by
  cases rep with
  | number h => cases h <;>
      cases a <;> simp [codec.core.option.Option.Insts.CodecMember.decode, Member.input,
        Member.outcome, V2.Param.optional] at read ⊢ <;> rw [read] <;> simp [codec.P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, codec.core.option.Option.Some.constructor]
  | _ => cases a <;> simp [codec.core.option.Option.Insts.CodecMember.decode,
      V2.Param.optional, Member.outcome] at read ⊢ <;> rw [read] <;> simp [codec.P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, codec.core.option.Option.Some.constructor]

theorem optionalText {v j} (rep : Represents v j) :
    codec.core.option.Option.Insts.CodecMember.decode
      codec.alloc.string.String.Insts.CodecMember v =
        ok (Member.outcome (V2.Param.maybe V2.Json.string? j)) := by
  exact optional rep _ _ (text rep)

theorem firstKey {k v es} (fits : Fits ((k,v)::es)) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref k =
      ok (toStr k (fits k v (by simp))) := by
  have good : k.utf8ByteSize ≤ Std.U32.max := by simpa using fits k v (by simp)
  simp [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, good]

theorem rest {k v es} (fits : Fits ((k,v)::es)) : Fits es :=
  fun s a mem => fits s a (by simp [mem])

def Checks {α β : Type} (project : α → β) (spec : Option β)
    (actual : Result (core.result.Result α Failure)) :=
  ∃ r, actual = ok r ∧ (match r with
    | .Ok p => spec = some (project p)
    | .Err _ => spec = none)

end Codec

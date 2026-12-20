import CodecMember

open Aeneas Aeneas.Std Result codec
open V2.Param

namespace Codec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  codec.P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once
  codec.core.option.Option.Some.constructor
  codec.unknown codec.duplicate codec.missing codec.step

private def key {T} (k : String) (s a m : T) : core.result.Result (Option T) Failure :=
  if k = "session" then .Ok (some s)
  else if k = "after" then .Ok (some a)
  else if k = "max_bytes" then .Ok (some m)
  else .Err .Unknown

private theorem keys {k v es} (fits : Fits ((k,v)::es)) :
    codec.tail.next_key ⟨(k,v)::es, none⟩ =
      ok (key k .field0 .field1 .field2, ⟨es, some v⟩) ∧
    codec.record.next_key ⟨(k,v)::es, none⟩ =
      ok (key k .field0 .field1 .field2, ⟨es, some v⟩) := by
  simp [codec.tail.next_key, codec.record.next_key, firstKey fits,
    codec.tail.visit_str, codec.record.visit_str,
    Str.Insts.CoreCmpPartialEqStr.eq, RustString.toStr_inj, key]
  repeat first | split | simp_all

private theorem failed {α β} (proj : α → β) (e : Failure) :
    Checks proj none (ok (.Err e)) := ⟨_,rfl,rfl⟩

def tailView (t : TailParams) : Window := (t.session,t.after.val,t.max_bytes.map UScalar.val)
def recordView (t : RecordParams) : Window := (t.session,t.after.val,t.max_bytes.map UScalar.val)

private def pending (fs : Fields) (s : Option String) (a : Option Std.U64) (m : Option (Option Std.U64)) :=
  complete fs s (a.map UScalar.val) (m.map (Option.map UScalar.val))

attribute [local simp] failed codec.tail.read_loop.body codec.record.read_loop.body
  codec.core.option.Option.Insts.CoreDefaultDefault.default MapDeserializer.next_value
  Member.outcome

theorem windowSpec (es : Entries) (fs : Fields) (rep : Rep es fs) (fits : Fits es)
    (s : Option String) (a : Option Std.U64) (m : Option (Option Std.U64)) :
    Checks tailView (pending fs s a m) (codec.tail.read_loop ⟨es,none⟩ s a m) ∧
    Checks recordView (pending fs s a m) (codec.record.read_loop ⟨es,none⟩ s a m) := by
  induction es generalizing fs s a m with
  | nil =>
    cases rep
    rw [codec.tail.read_loop, codec.record.read_loop, loop.eq_1, loop.eq_1]
    cases s <;> cases a <;> cases m <;>
      simp [pending, V2.Param.done, codec.tail.next_key, codec.record.next_key] <;>
      exact ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩
  | cons p es ih =>
    rcases p with ⟨k,v⟩
    obtain ⟨j,js,rfl,hv,more⟩ := cons rep
    specialize ih js more (rest fits)
    have ⟨t,r⟩ := keys fits
    rw [codec.tail.read_loop, codec.record.read_loop, loop.eq_1, loop.eq_1]
    by_cases hs : k = "session"
    · subst k
      have read := text hv
      cases s with
      | some s => simp [t,r,key,pending,session]
      | none =>
        cases h : j.string? with
        | none => rw [h] at read; simp [t,r,key,pending,session,h,read]
        | some z =>
          rw [h] at read
          simp [t,r,key,pending,session,h,read]
          simpa [codec.tail.read_loop,codec.record.read_loop,pending] using ih (some z) a m
    by_cases ha : k = "after"
    · subst k
      obtain ⟨i,read,same⟩ := unsigned hv
      cases a with
      | some a => simp [t,r,key,pending,after]
      | none =>
        cases i with
        | none => simp [t,r,key,pending,after,← same,read]
        | some z =>
          simp [t,r,key,pending,after,← same,read]
          simpa [codec.tail.read_loop,codec.record.read_loop,pending] using ih s (some z) m
    by_cases hm : k = "max_bytes"
    · subst k
      obtain ⟨i,run,same⟩ := unsigned hv
      have read := optional hv codec.U64.Insts.CodecMember i run
      have opt : (V2.Param.optional j i).map (Option.map UScalar.val) =
          V2.Param.optional j j.u64? := by
        rw [← same]
        cases j <;> cases i <;> rfl
      cases m with
      | some m => simp [t,r,key,pending,maximum]
      | none =>
        cases h : V2.Param.optional j i with
        | none =>
          rw [h] at read opt
          simp [t,r,key,pending,maximum,← opt,read]
        | some z =>
          rw [h] at read opt
          simp [t,r,key,pending,maximum,← opt,read]
          simpa [codec.tail.read_loop,codec.record.read_loop,pending] using ih s a (some z)
    · simp [t,r,key,hs,ha,hm,pending,V2.Param.unknown _ _ _ _ k j hs ha hm]

end Codec

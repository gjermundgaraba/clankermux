import CodecVisit
import CodecSingle

open Aeneas Aeneas.Std Result codec
open V2.Param

namespace Codec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  codec.P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once
  codec.core.option.Option.Some.constructor
  codec.unknown codec.duplicate codec.missing codec.step MapDeserializer.next_value
  codec.core.option.Option.Insts.CoreDefaultDefault.default Member.outcome
  Str.Insts.CoreCmpPartialEqStr.eq RustString.toStr_inj
  finished advances V2.Param.head V2.Param.invalid V2.Param.take absent absentLeft
  codec.signal.read_loop.body codec.signal.next_key codec.signal.visit_str
  codec.label.read_loop.body codec.label.next_key codec.label.visit_str
  codec.subscribe.read_loop.body codec.subscribe.next_key codec.subscribe.visit_str
  codec.detach.read_loop.body codec.detach.next_key codec.detach.visit_str
  codec.follow.read_loop.body codec.follow.next_key codec.follow.visit_str

variable (es : Entries) (fs : Fields) (rep : Rep es fs) (fits : Fits es)
include rep fits

theorem sessionSpec : Checks SessionParams.session (bySession fs) (codec.session.read ⟨es,none⟩) := by
  refine Codec.single "session" none V2.Json.string? SessionParams.mk SessionParams.session
    codec.session.read_loop.body ?_ ?_ es fs rep fits
  · intro x
    cases x <;> simp [codec.session.read_loop.body, codec.session.next_key]
  · intro k v rest x bound j hv
    refine ⟨j.string?,by cases j.string? <;> rfl,?_⟩
    by_cases h : k = "session"
    · subst k
      cases x <;> cases b : j.string? <;>
        simp [codec.session.read_loop.body, codec.session.next_key, codec.session.visit_str,
          firstKey bound, text hv, b, advance]
    simp [codec.session.read_loop.body, codec.session.next_key, codec.session.visit_str, firstKey bound, advance, h]

theorem listSpec : Checks ListParams.after (listAfter fs) (codec.list.read ⟨es,none⟩) := by
  refine Codec.single "after" (some none) (maybe V2.Json.string?) ListParams.mk ListParams.after
    codec.list.read_loop.body ?_ ?_ es fs rep fits
  · intro x
    cases x <;> simp [codec.list.read_loop.body, codec.list.next_key]
  · intro k v rest x bound j hv
    refine ⟨maybe V2.Json.string? j,by cases maybe V2.Json.string? j <;> rfl,?_⟩
    by_cases h : k = "after"
    · subst k
      cases x <;> cases b : maybe V2.Json.string? j <;>
        simp [codec.list.read_loop.body, codec.list.next_key, codec.list.visit_str,
          firstKey bound, optionalText hv, b, advance]
    simp [codec.list.read_loop.body, codec.list.next_key, codec.list.visit_str, firstKey bound, advance, h]

theorem annotations :
    Checks (fun p => (p.session,p.signal)) (annotated "signal" fs none none)
      (codec.signal.read ⟨es,none⟩) ∧
    Checks (fun p => (p.session,p.label)) (annotated "label" fs none none)
      (codec.label.read ⟨es,none⟩) := by
  constructor
  · refine visitor (S := Option String × Option String) (fun (p : SignalParams) => (p.session,p.signal))
      (fun xs x => annotated "signal" xs x.1 x.2)
      (fun (m,s,n) => codec.signal.read_loop.body m s n) ?_ ?_ es fs rep fits (none,none)
    · rintro ⟨s,n⟩
      cases s <;> cases n <;> simp [annotated,slot,both,restrict]
    · rintro k v rest bound j hv js ⟨s,n⟩
      by_cases h : k = "session"
      · subst k; cases s <;> cases b : j.string? <;> simp [annotated,text hv,b,firstKey bound]
      by_cases h' : k = "signal"
      · subst k; cases n <;> cases b : j.string? <;> simp [annotated,text hv,b,firstKey bound]
      simp [annotated,h,h',firstKey bound]
  · refine visitor (S := Option String × Option String) (fun (p : LabelParams) => (p.session,p.label))
      (fun xs x => annotated "label" xs x.1 x.2)
      (fun (m,s,n) => codec.label.read_loop.body m s n) ?_ ?_ es fs rep fits (none,none)
    · rintro ⟨s,n⟩
      cases s <;> cases n <;> simp [annotated,slot,both,restrict]
    · rintro k v rest bound j hv js ⟨s,n⟩
      by_cases h : k = "session"
      · subst k; cases s <;> cases b : j.string? <;> simp [annotated,text hv,b,firstKey bound]
      by_cases h' : k = "label"
      · subst k; cases n <;> cases b : j.string? <;> simp [annotated,text hv,b,firstKey bound]
      simp [annotated,h,h',firstKey bound]

theorem subscribeSpec :
    Checks (fun p => (p.after.map UScalar.val,p.incarnation)) (subscription fs none none)
      (codec.subscribe.read ⟨es,none⟩) := by
  refine visitor (S := Option (Option Std.U64) × Option (Option String))
    (fun (p : SubscribeParams) => (p.after.map UScalar.val,p.incarnation))
    (fun xs x => subscription xs (x.1.map (Option.map UScalar.val)) x.2)
    (fun (m,a,i) => codec.subscribe.read_loop.body m a i) ?_ ?_ es fs rep fits (none,none)
  · rintro ⟨a,i⟩
    cases a <;> cases i <;> simp [subscription,slot,both,restrict]
  · rintro k v rest bound j hv js ⟨a,i⟩
    by_cases h : k = "after"
    · subst k
      obtain ⟨n,read,same⟩ := optionalUnsigned hv
      cases a <;> cases n <;> simp [subscription,read,←same,firstKey bound]
    by_cases h' : k = "incarnation"
    · subst k
      cases i <;> cases b : maybe V2.Json.string? j <;> simp [subscription,optionalText hv,b,firstKey bound]
    simp [subscription,h,h',firstKey bound]

theorem detachSpec :
    Checks (fun p => (p.session,p.channel.val,p.reason)) (disconnection fs none none none)
      (codec.detach.read ⟨es,none⟩) := by
  refine visitor (S := Option String × Option Std.U64 × Option (Option String))
    (fun (p : DetachParams) => (p.session,p.channel.val,p.reason))
    (fun xs x => disconnection xs x.1 (x.2.1.map UScalar.val) x.2.2)
    (fun (m,s,c,r) => codec.detach.read_loop.body m s c r) ?_ ?_ es fs rep fits (none,none,none)
  · rintro ⟨s,c,r⟩
    cases s <;> cases c <;> cases r <;> simp [disconnection,slot,both,restrict]
  · rintro k v rest bound j hv js ⟨s,c,r⟩
    by_cases hs : k = "session"
    · subst k; cases s <;> cases b : j.string? <;> simp [disconnection,text hv,b,firstKey bound]
    by_cases hc : k = "channel"
    · subst k
      obtain ⟨n,read,same⟩ := unsigned hv
      cases c <;> cases n <;> simp [disconnection,read,←same,firstKey bound]
    by_cases hr : k = "reason"
    · subst k
      cases r <;> cases b : maybe V2.Json.string? j <;> simp [disconnection,optionalText hv,b,firstKey bound]
    simp [disconnection,hs,hc,hr,firstKey bound]

theorem followSpec :
    Checks (fun p => (p.session,p.after.val,p.timeout_ms.map UScalar.val,p.max_bytes.map UScalar.val))
      (progress fs none none none none) (codec.follow.read ⟨es,none⟩) := by
  refine visitor (S := Option String × Option Std.U64 × Option (Option Std.U64) × Option (Option Std.U64))
    (fun (p : FollowParams) => (p.session,p.after.val,p.timeout_ms.map UScalar.val,p.max_bytes.map UScalar.val))
    (fun xs x => progress xs x.1 (x.2.1.map UScalar.val)
      (x.2.2.1.map (Option.map UScalar.val)) (x.2.2.2.map (Option.map UScalar.val)))
    (fun (m,s,a,t,b) => codec.follow.read_loop.body m s a t b)
    ?_ ?_ es fs rep fits (none,none,none,none)
  · rintro ⟨s,a,t,b⟩
    cases s <;> cases a <;> cases t <;> cases b <;> simp [progress,slot,both,restrict]
  · rintro k v rest bound j hv js ⟨s,a,t,b⟩
    by_cases hs : k = "session"
    · subst k; cases s <;> cases h : j.string? <;> simp [progress,text hv,h,firstKey bound]
    by_cases ha : k = "after"
    · subst k
      obtain ⟨n,read,same⟩ := unsigned hv
      cases a <;> cases n <;> simp [progress,read,←same,firstKey bound]
    obtain ⟨n,read,same⟩ := optionalUnsigned hv
    by_cases ht : k = "timeout_ms"
    · subst k; cases t <;> cases n <;> simp [progress,read,←same,firstKey bound]
    by_cases hb : k = "max_bytes"
    · subst k; cases b <;> cases n <;> simp [progress,read,←same,firstKey bound]
    simp [progress,hs,ha,ht,hb,firstKey bound]

end Codec

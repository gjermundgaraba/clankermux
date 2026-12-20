import CodecInput
import CodecWindowCore

open Aeneas Aeneas.Std Result

namespace Codec

def tail (es : Entries) (diagnostic : Failure → String) :
    Result (core.result.Result gate.proto.message.TailParams String) :=
  project (fun p => ⟨p.session,p.after,p.max_bytes⟩) diagnostic (codec.tail.read ⟨es,none⟩)

def record (es : Entries) (diagnostic : Failure → String) :
    Result (core.result.Result gate.proto.message.RecordParams String) :=
  project (fun p => ⟨p.session,p.after,p.max_bytes⟩) diagnostic (codec.record.read ⟨es,none⟩)

theorem tailSpec (es : Entries) (fields : V2.Param.Fields) (rep : Rep es fields)
    (fits : Fits es) (diagnostic : Failure → String) :
    ∃ answer, tail es diagnostic = ok answer ∧
      (match answer with
      | .Ok p => V2.Param.window fields = some (p.session,p.after.val,p.max_bytes.map UScalar.val)
      | .Err _ => V2.Param.window fields = none) := by
  obtain ⟨x,run,same⟩ := projected (windowSpec es fields rep fits none none none).1
      (fun p => (⟨p.session,p.after,p.max_bytes⟩ : gate.proto.message.TailParams)) diagnostic
      (fun p => (p.session,p.after.val,p.max_bytes.map UScalar.val)) (fun _ => rfl)
  refine ⟨x, run, ?_⟩
  cases x <;> exact same

theorem recordSpec (es : Entries) (fields : V2.Param.Fields) (rep : Rep es fields)
    (fits : Fits es) (diagnostic : Failure → String) :
    ∃ answer, record es diagnostic = ok answer ∧
      (match answer with
      | .Ok p => V2.Param.window fields = some (p.session,p.after.val,p.max_bytes.map UScalar.val)
      | .Err _ => V2.Param.window fields = none) := by
  obtain ⟨x,run,same⟩ := projected (windowSpec es fields rep fits none none none).2
      (fun p => (⟨p.session,p.after,p.max_bytes⟩ : gate.proto.message.RecordParams)) diagnostic
      (fun p => (p.session,p.after.val,p.max_bytes.map UScalar.val)) (fun _ => rfl)
  refine ⟨x, run, ?_⟩
  cases x <;> exact same

end Codec

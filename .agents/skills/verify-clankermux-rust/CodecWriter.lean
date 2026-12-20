import CodecExample
import CallErrors

open Aeneas Aeneas.Std Result

namespace Codec

abbrev Reply := gate.proto.message.Cancelled

def encode (r : Reply) : V2.Json := .obj [("cancelled",.bool r.cancelled)]

def output (id : Std.I64) (code : codec.WireErrorCode) (msg : String) :=
  Producer.produced
    (codec.ErrorMessage.Insts.CodecEncode.serialize ⟨some id,code,msg⟩ ())
    (V2.Payload.errorObject (some id.val) (Producer.code code) msg)

def errorAttempt (id : Std.I64) (code : gate.proto.message.ErrorCode)
    (label : codec.WireErrorCode) (msg : String) :=
  let size := (V2.Payload.errorObject (some id.val) (Admission.error code) msg).bytes
  Admission.error code = Producer.code label ∧ output id label msg ∧
    ∀ w : gate.Writer, Budget.Encoded w.error size →
      let actual := Budget.details w size msg
      w.reject id (code,msg) = ok (false,.Error,0#u32,⟨some id,code,actual⟩) ∧
      output id label actual

theorem rejectionWriter (id : Std.I64) (code : gate.proto.message.ErrorCode)
    (label : codec.WireErrorCode) (same : Admission.error code = Producer.code label) (msg : String) :
    errorAttempt id code label msg := by
  unfold errorAttempt
  refine ⟨same, Producer.reject (some id) label msg, ?_⟩
  intro w encoded actual
  exact ⟨(Budget.contexts w 0#u32 id code msg encoded).2.1, Producer.reject (some id) label actual⟩

def replyAttempt (id : Std.I64) (r : Reply) :=
  let size := (V2.Payload.replyObject id.val (encode r)).bytes
  Producer.produced (codec.pair ⟨id,⟨r.cancelled⟩⟩ ()) (V2.Payload.replyObject id.val (encode r)) ∧
    ∀ w : gate.Writer, Budget.Encoded w.reply size →
      (size > w.max_frame.val → Budget.Encoded w.error (Budget.oversizeError id.val).bytes) →
      let text := Budget.details w (Budget.oversizeError id.val).bytes "reply exceeds max_frame"
      if size ≤ w.max_frame.val then
        gate.Writer.impl.reply w id r = ok (.Ok (.Reply,0#u32,⟨id,r⟩))
      else
        gate.Writer.impl.reply w id r = ok (.Err (false,.Error,0#u32,⟨some id,.LimitExceeded,text⟩)) ∧
        output id .LimitExceeded text

theorem replyWriter (id : Std.I64) (r : Reply) : replyAttempt id r := by
  unfold replyAttempt
  intro size
  refine ⟨Producer.answer id r.cancelled, ?_⟩
  intro w frame error text
  rw [Budget.reply w id r frame error]
  by_cases small : size ≤ w.max_frame.val
  · rw [ite_eq_left small,ite_eq_left small]
  · rw [ite_eq_right small,ite_eq_right small]
    exact ⟨rfl, Producer.reject (some id) .LimitExceeded text⟩

end Codec

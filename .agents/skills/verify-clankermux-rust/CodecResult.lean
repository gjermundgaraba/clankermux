import CodecWriter
import V2.TailShape

open Aeneas Aeneas.Std Result codec

namespace Producer

def response {T : Type} (m : V2.Method) (encoder : Encode T) (value : T) (body : V2.Json) :=
  V2.Payload.result .send m body ∧ produced (encoder.serialize value ()) body

theorem offer {T : Type} {m encoder body} {value : T} (h : response m encoder value body)
    (id : Std.I64) (w : gate.Writer)
    (encoded : Budget.Encoded w.reply (V2.Payload.replyObject id.val body).bytes)
    (fail : (V2.Payload.replyObject id.val body).bytes > w.max_frame.val →
      Budget.Encoded w.error (Budget.oversizeError id.val).bytes) :
    let size := (V2.Payload.replyObject id.val body).bytes
    produced (Reply.Insts.CodecEncode.serialize encoder ⟨id,value⟩ ())
        (V2.Payload.replyObject id.val body) ∧
      if size ≤ w.max_frame.val then
        gate.Writer.impl.reply w id value = ok (.Ok (.Reply,0#u32,⟨id,value⟩)) ∧
          V2.Payload.result .send m body
      else
        let msg := Budget.details w (Budget.oversizeError id.val).bytes "reply exceeds max_frame"
        gate.Writer.impl.reply w id value =
            ok (.Err (false,.Error,0#u32,⟨some id,.LimitExceeded,msg⟩)) ∧
          produced (ErrorMessage.Insts.CodecEncode.serialize ⟨some id,.LimitExceeded,msg⟩ ())
            (Budget.replaced w.max_frame.val id.val) := by
  intro size
  refine ⟨wrap encoder id value body h.2, ?_⟩
  rw [Budget.reply w id value encoded fail]
  by_cases small : size ≤ w.max_frame.val
  · rw [ite_eq_left small,ite_eq_left small]
    exact ⟨rfl,h.1⟩
  · rw [ite_eq_right small,ite_eq_right small]
    exact ⟨rfl,reject (some id) .LimitExceeded _⟩

theorem errorFrame (w : gate.Writer) (ch : Std.U32) (id : Option Std.I64)
    (err : gate.proto.message.ErrorCode) (tag : WireErrorCode) (same : Admission.error err = code tag)
    (msg : String)
    (encoded : Budget.Encoded w.error
      (V2.Payload.errorObject (id.map IScalar.val) (Admission.error err) msg).bytes) :
    let size := (V2.Payload.errorObject (id.map IScalar.val) (Admission.error err) msg).bytes
    let text := Budget.details w size msg
    w.error_frame ch id (err,msg) = ok (.Error,ch,⟨id,err,text⟩) ∧
      produced (ErrorMessage.Insts.CodecEncode.serialize ⟨id,tag,msg⟩ ())
        (V2.Payload.errorObject (id.map IScalar.val) (Admission.error err) msg) ∧
      produced (ErrorMessage.Insts.CodecEncode.serialize ⟨id,tag,text⟩ ())
        (V2.Payload.errorObject (id.map IScalar.val) (Admission.error err) text) := by
  intro size text
  refine ⟨Budget.errorFrame w ch id err msg encoded, ?_⟩
  rw [same]
  exact ⟨reject id tag msg, reject id tag text⟩

theorem empty (m : V2.Method) :
    response m ⟨codec.Empty.Insts.CodecEncode.serialize⟩ () (.obj []) ↔
      m ∈ [.stop, .end, .signal, .remove, .resize, .detach] := by
  have image : produced (codec.Empty.Insts.CodecEncode.serialize () ()) (.obj []) :=
    ⟨_, emptyBody, .record (by simp) .nil⟩
  unfold response
  rw [and_iff_left image]
  cases m <;> decide +kernel

open V2.Payload.Fields

theorem started (s : Started) :
    response .run ⟨Started.Insts.CodecEncode.serialize⟩ s
      (.obj [("session",.str s.session), ("log",.str s.log)]) := by
  refine ⟨?_, _, startedBody s, .record (by simp) ?_⟩
  · apply obj (by decide)
    exact one (text _) (by simp) (one (text _) (by simp) fieldsDone)
  · exact .cons "session" (.text _) (.cons "log" (.text _) .nil)

def page (v : Tail) : V2.Tail.Page :=
  ⟨v.text, v.start_offset.val, v.next_offset.val, v.complete, v.truncated⟩

theorem tail (v : Tail) :
    response .tail ⟨Tail.Insts.CodecEncode.serialize⟩ v (V2.Payload.tailObject (page v)) := by
  refine ⟨V2.Payload.tailShape _ ?_ ?_, _, tailBody v, ?_⟩
  · simp only [page]; scalar_tac
  · simp only [page]; scalar_tac
  · rcases v with ⟨_,_,_,_,_|_⟩ <;>
      refine .record (by simp [page]) (.cons "text" (.text _)
        (.cons "start_offset" (.unsigned _) (.cons "next_offset" (.unsigned _)
          (.cons "complete" (.bool _) ?_))))
    · exact .skip .nil
    · exact .cons "truncated" (.bool true) .nil

end Producer

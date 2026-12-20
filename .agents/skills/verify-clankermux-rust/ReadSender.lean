import ReadHelpers
import V2.ReadFailure
import V2.ReadShape

open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof

theorem sender (r : Read) : V2.Payload.result .send .read (V2.Payload.readObject (reply r)) := by
  apply V2.Payload.readShape
  · change r.cols.val < _
    scalar_tac
  · change r.rows.val < _
    scalar_tac
  · intro pos h
    simp [reply] at h
    obtain ⟨cursor,_,rfl⟩ := h
    constructor <;> scalar_tac
  · change r.offset.val < _
    scalar_tac

theorem success {d : Calls} {s : Session} {i : Inputs} (h : Helpers d i s)
    {request codec result scroll room raw}
    (checked : Checked codec result (V2.Read.read request (some (i.snapshot s)) i.engine scroll room))
    (okRaw : result = ok (.Ok raw)) :
    ∃ t, let v := reply (response s t)
      V2.Read.read request (some (i.snapshot s)) i.engine scroll room = .ok v ∧
      codec v = .Ok raw ∧ V2.Json.textBytes v.text ≤ room ∧
      V2.Payload.result .send .read (V2.Payload.readObject v) := by
  obtain ⟨actual,call,out⟩ := checked
  rw [okRaw] at call
  simp at call
  subst actual
  simp only [value] at out
  simp only [V2.Read.read,Bind.bind,Except.bind,pure,Except.pure] at out ⊢
  split at out
  · contradiction
  · split at out
    · contradiction
    · split at out
      · contradiction
      · rename_i text render
        refine ⟨⟨text.text, text.truncated⟩,?_,?_,?_,sender _⟩
        · simp_all only [metadata d i s h,rendered]
        · rw [metadata d i s h]
          simp only [encode] at out
          split at out
          · cases out; assumption
          · contradiction
        · exact V2.Read.rendered render

theorem rejection {codec model result code msg}
    (checked : Checked codec result model) (rejected : result = ok (.Err (code,msg))) :
    model = .error (error code) ∨
      error code = .internal ∧ ∃ v e, model = .ok v ∧ codec v = .Err e := by
  obtain ⟨actual,call,out⟩ := checked
  rw [rejected] at call
  simp at call
  subst actual
  cases model with
  | error e => simp_all [encode,value]
  | ok v =>
    cases e : codec v with
    | Ok _ => simp [encode,value,e] at out
    | Err message => exact .inr ⟨by simpa [encode,value,e] using out,v,message,rfl,e⟩

theorem handlerFailure {codec request found engine scroll room result code msg}
    (checked : Checked codec result (V2.Read.read request found engine scroll room))
    (rejected : result = ok (.Err (code,msg))) : V2.Read.Failure (error code) := by
  rcases rejection checked rejected with model | ⟨internal, _⟩
  · exact V2.Read.failure model
  · exact .inr (.inr (.inr internal))

end ReadProof

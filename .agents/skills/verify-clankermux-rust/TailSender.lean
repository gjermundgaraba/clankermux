import RecordText
import V2.TailShape

open Aeneas Aeneas.Std Result V2.Payload

theorem TailCaller.outcome {actual model} (checked : TailCaller.View actual model) :
    match model with
    | .ok p => result .send .tail (tailObject p)
    | .error e => e = .invalidRequest ∨ e = .limitExceeded := by
  cases model with
  | error e => cases e <;> first | exact .inl rfl | exact .inr rfl | exact False.elim checked
  | ok p =>
    obtain ⟨r,_,_,start,stop,_,_⟩ := checked
    apply tailShape
    · rw [← start]; scalar_tac
    · rw [← stop]; scalar_tac

theorem Record.outcome {actual model} (checked : Record.Rendered actual model) :
    match model with
    | .ok r => result .send .record (recordedObject r.exit r.offset r.tail)
    | .error e => e = .invalidRequest ∨ e = .noSuchSession ∨ e = .internal := by
  cases model with
  | error e =>
    obtain ⟨code,_,_,mapped⟩ := checked
    cases code <;> simp [Follow.error] at mapped <;> simp [← mapped]
  | ok r =>
    obtain ⟨v,_,rfl⟩ := checked
    apply recordedShape
    · change ExitFits (Follow.status v.exit)
      cases v.exit
      · simp [Follow.status,ExitFits,V2.Payload.I32]; scalar_tac
      · trivial
    all_goals simp only [Record.filterText]; scalar_tac

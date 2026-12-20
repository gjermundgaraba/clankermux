import V2.AttachmentEnd

namespace V2.Client

open AttachmentEnd

inductive Reaction where
  | closed
  | bell
  | retry
  | failed
  deriving DecidableEq

def react : Notice → Reaction
  | .closed .. => .closed
  | .error code _ =>
    if code.keepsAttachment then .bell
    else if code = .tooSlow then .retry else .failed

theorem retained (n : Notice) : react n = .bell ↔ n.ends = false := by
  cases n with
  | closed => simp [react, Notice.ends]
  | error k => cases k <;> simp [react, Notice.ends, ErrorCode.keepsAttachment]

theorem retry (n : Notice) :
    react n = .retry ↔ ∃ message, n = .error .tooSlow message := by
  cases n with
  | closed => simp [react]
  | error k => cases k <;> simp [react, ErrorCode.keepsAttachment]

inductive Display (T : Type) where
  | opening
  | snapshot (current transfer : Option T)
  | streaming (term : T)
  | ended (term : Option T)

variable {T : Type}

def Display.current : Display T → Option T
  | .opening => none
  | .snapshot current _ => current
  | .streaming term => some term
  | .ended term => term

def Display.gap (_ : Display T) : Display T := .opening

theorem discarded (before : Display T) :
    before.gap = .opening ∧ before.gap.current = none := ⟨rfl,rfl⟩

def Display.finish : Display T → Display T
  | .snapshot _ transfer => .ended transfer
  | other => .ended other.current

def Display.after (before : Display T) (n : Notice) : Display T :=
  if n.ends then before.finish else before

theorem stable (before : Display T) (notice : Notice) :
    before.finish.after notice = before.finish ∧
      (before.after notice).finish = before.finish := by
  cases h : notice.ends <;> cases before <;> simp [Display.after,h,Display.finish,Display.current]

end V2.Client

import V2.Finality

namespace V2.Client

def heldLimit : Nat := 4 * 1024 * 1024

def charge (width : Nat) (payloads : List Nat) : Nat := payloads.sum + payloads.length * width

inductive Decision where
  | dispatch
  | defer
  | overflow
  deriving DecidableEq, Repr

def receive (width : Nat) (held : List Nat) (frame : StreamFrame) (payload : Nat) : Decision :=
  if frame = .output ∧ held = [] then .dispatch
  else if charge width (held ++ [payload]) ≤ heldLimit then .defer else .overflow

theorem charged (width : Nat) (held : List Nat) (n : Nat) :
    charge width (held ++ [n]) = charge width held + (n + width) := by
  simp [charge, Nat.add_mul]; omega

theorem dispatch (width : Nat) (held : List Nat) (frame : StreamFrame) (n : Nat) :
    receive width held frame n = .dispatch ↔ frame = .output ∧ held = [] := by
  unfold receive
  split <;> grind

theorem fits (width : Nat) (held : List Nat) (frame : StreamFrame) (n : Nat) :
    receive width held frame n = .defer ↔
      (frame ≠ .output ∨ held ≠ []) ∧ charge width (held ++ [n]) ≤ heldLimit := by
  unfold receive
  split <;> grind

def replay {α : Type} (held : List α) (succeeded : Nat) : List α :=
  held.take (succeeded + 1)

theorem attemptedPrefix {α : Type} (earlier later : List α) (bad : α) :
    replay (earlier ++ bad :: later) earlier.length = earlier ++ [bad] := by
  induction earlier <;> simp_all [replay]

inductive Completion where
  | rejected
  | stream
  | ended
  deriving DecidableEq

def finish (ready drained finished transferred exited : Bool) : Completion :=
  if ready && drained && finished && transferred then
    if exited then .ended else .stream
  else .rejected

theorem finish_iff (ready drained finished transferred exited : Bool) :
    finish ready drained finished transferred exited ≠ .rejected ↔
      ready ∧ drained ∧ finished ∧ transferred := by
  cases exited <;> simp [finish]

end V2.Client

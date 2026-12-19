import V2.Errors

namespace V2.Read

inductive Format where
  | text | vt | html
  deriving DecidableEq, Repr

inductive Scope where
  | screen | history | alternate | lastCommand
  deriving DecidableEq, Repr

inductive Rows where
  | screen (lines : Nat)
  | history | alternate | lastCommand
  deriving DecidableEq, Repr

def format (f : Option Format) : Format := f.getD .text

def select (scope : Option Scope) (scrollback : Option Nat) : Except ErrorCode Rows :=
  match scope.getD .screen, scrollback with
  | .screen, n => .ok (.screen (n.getD 0))
  | .history, none => .ok .history
  | .alternate, none => .ok .alternate
  | .lastCommand, none => .ok .lastCommand
  | _, some _ => .error .invalidRequest

theorem scrollbackOnly (scope : Option Scope) (n : Nat) :
    select scope (some n) = .error .invalidRequest ↔ scope.getD .screen ≠ .screen := by
  cases scope with
  | none => simp [select]
  | some s => cases s <;> simp [select]

theorem defaults : select none none = .ok (.screen 0) ∧ format none = .text := ⟨rfl, rfl⟩

end V2.Read

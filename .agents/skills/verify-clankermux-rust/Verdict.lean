import Upgrade
import V2.Verdict

open Aeneas Aeneas.Std Result V2.Carrier

namespace Carrier

def verdict {R : Type} : core.result.Result R gate.ErrorResponse × Option gate.Access →
    Option (Except Nat V2.Authority)
  | (.Ok _, some a) => some (.ok (Admission.authority a))
  | (.Err ⟨.FORBIDDEN, _⟩, none) => some (.error 403)
  | _ => none

theorem callback {R : Type} (a : Option V2.Authority) (message : Option String) (response : R) :
    ∃ pair, gate.callback (authorization a message) response none = ok pair ∧
      verdict pair = some (authorizeUpgrade a) ∧
      (a = none → pair.1 = .Err ⟨.FORBIDDEN, message⟩ ∧ pair.2 = none) := by
  cases a with
  | none => exact ⟨_, denied response message, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | some actual =>
    obtain ⟨_, _, issued, grant, _⟩ := upgraded response () () true (access actual)
    rw [grant] at issued
    refine ⟨_, issued, ?_, by simp⟩
    cases actual <;> rfl

theorem rejected {R T : Type} (response : R) (reason : Option String) (accepted : T) :
    ∃ pair,
      gate.callback (.Err reason) response none = ok pair ∧ verdict pair = some (.error 403) ∧
      pair.2 = none ∧
      gate.proxy_ready (S := Unit) (.Ok (.Err ())) accepted = ok none ∧
      gate.browser_ready (S := Unit) (.Ok (.Err ())) accepted = ok none := by
  exact ⟨_, denied _ _, rfl, rfl, rfl, rfl⟩

end Carrier

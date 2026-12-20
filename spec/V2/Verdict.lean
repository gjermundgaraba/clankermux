import V2.Carrier

namespace V2.Carrier

def authorizeUpgrade (access : Option Authority) : Except Nat Authority :=
  match access with
  | some a => .ok a
  | none => .error 403

theorem noPublicBrowser (value : Option String) :
    authorizeUpgrade (browser [] value) = .error 403 := by rw [empty]; rfl

theorem oneValue (headers : List (Option String)) (a : Authority)
    (admitted : authorizeUpgrade (proxy headers) = .ok a) :
    ∃ field, headers = [some field] ∧ parse field = some a := by
  rcases headers with (_ | ⟨_|v, _|tail⟩)
  all_goals try contradiction
  all_goals simp [authorizeUpgrade, proxy] at admitted
  all_goals split at admitted
  all_goals simp_all

end V2.Carrier

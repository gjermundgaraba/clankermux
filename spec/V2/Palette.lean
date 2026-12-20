import V2.Queries
namespace V2.Queries

def Profile.defaults (p : Profile) : List (Kind × Color) :=
  [(.foreground, p.color .foreground),
   (.background, p.color .background),
   (.cursor, p.color .cursor)]

def Profile.selected (p : Profile) := choose belowHalf p.scheme p.background

def reportKnown (before : Option V2.Size.Scheme) (after : V2.Size.Scheme)
    (enabled : Nat → Bool) : Prop :=
  before ≠ some after ∧ enabled 2031

open V2.Size (Scheme)

def schemeMode : Nat := 2031

def notify (before after : Option Scheme) (reads : Nat → Bool) : Option Scheme :=
  match after with
  | none => none
  | some s => if before ≠ some s ∧ reads schemeMode then some s else none

theorem changed (before after : Option Scheme) (reads : Nat → Bool) (s : Scheme) :
    notify before after reads = some s ↔ after = some s ∧ reportKnown before s reads := by
  cases after <;> simp [notify,schemeMode,reportKnown]
  grind

theorem cleared (before : Option Scheme) (reads : Nat → Bool) :
    notify before none reads = none := by rfl

theorem unchanged (answer : Option Scheme) (reads : Nat → Bool) :
    notify answer answer reads = none := by cases answer <;> simp [notify]

def latest (before : Option V2.Size.Scheme) (report : Option Profile) :=
  match report with
  | none => before
  | some p => p.selected

theorem replace {α : Type} (f : α → Profile) (a : Option V2.Size.Scheme) (p q : Option α) :
    latest (latest a (p.map f)) (q.map f) = latest a ((q.or p).map f) := by
  cases q <;> rfl

theorem omitted (a : Option V2.Size.Scheme) :
    latest a none = a ∧ latest a (some ⟨none,none,none,none⟩) = none := by
  exact ⟨rfl,rfl⟩

end V2.Queries

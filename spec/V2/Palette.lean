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

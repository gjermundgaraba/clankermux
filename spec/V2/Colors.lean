import V2.Size

namespace V2.Queries

inductive Kind where
  | foreground | background | cursor
  deriving DecidableEq

structure Color where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving DecidableEq, Repr

def fallback : Kind → Color
  | .foreground | .cursor => ⟨255,255,255⟩
  | .background => ⟨40,44,52⟩

def choose (below : Color → Bool) (scheme : Option V2.Size.Scheme) (bg : Option Color) : Option V2.Size.Scheme :=
  match scheme with
  | some s => some s
  | none => bg.map fun c => if below c then .dark else .light

structure Profile where
  foreground : Option Color
  background : Option Color
  cursor : Option Color
  scheme : Option V2.Size.Scheme

def Profile.color (p : Profile) (k : Kind) : Color :=
  let value := match k with
    | .foreground => p.foreground
    | .background => p.background
    | .cursor => p.cursor
  value.getD (fallback k)

structure Colors where
  profile : Profile
  child : Kind → Option Color

def Colors.query (s : Colors) (k : Kind) := (s.child k).getD (s.profile.color k)

def Colors.report (s : Colors) (p : Profile) := {s with profile := p}

def Colors.osc (s : Colors) (k : Kind) (c : Option Color) :=
  {s with child := fun j => if j = k then c else s.child j}

def Colors.scheme (s : Colors) (below : Color → Bool) :=
  choose below s.profile.scheme s.profile.background

theorem reported (s : Colors) (p : Profile) (k : Kind) (below : Color → Bool) :
    (s.report p).query k = (s.child k).getD (p.color k) ∧
    (s.report p).scheme below = choose below p.scheme p.background := by
  exact ⟨rfl, rfl⟩

theorem override (s : Colors) (p : Profile) (k : Kind) (c : Color) :
    let set := s.osc k (some c)
    set.query k = c ∧ (set.report p).query k = c := by
  simp [Colors.query, Colors.report, Colors.osc]

theorem reset (s : Colors) (p : Profile) (k : Kind) :
    ((s.report p).osc k none).query k = p.color k ∧
    ((s.osc k none).report p).query k = p.color k := by
  simp [Colors.query, Colors.report, Colors.osc]

theorem independent (s : Colors) (k : Kind) (c : Option Color) (below : Color → Bool) :
    (s.osc k c).scheme below = s.scheme below ∧
    ∀ j, j ≠ k → (s.osc k c).query j = s.query j := by
  refine ⟨rfl, ?_⟩
  intro j different
  simp [Colors.query, Colors.osc, different]

theorem profileDefaults (below : Color → Bool) :
    let p : Profile := ⟨some ⟨17,34,51⟩, none, some ⟨69,86,103⟩, none⟩
    let s : Colors := ⟨p, fun _ => none⟩
    s.query .foreground = ⟨17,34,51⟩ ∧ s.query .background = ⟨40,44,52⟩ ∧
    s.query .cursor = ⟨69,86,103⟩ ∧ s.scheme below = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end V2.Queries

import V2.Subscriber

namespace V2.Refresh

abbrev Catalog := String → Prop
abbrev View := String → Option Session

def empty : View := fun _ => none

def insert (v : View) (s : Session) : View :=
  fun key => if key = s.id then some s else v key

def apply (v : View) : Mutation → View
  | .upsert s => insert v s
  | .remove id => fun key => if key = id then none else v key
  | .other => v

def mutate (ids : Catalog) : Mutation → Catalog
  | .upsert s => fun key => key = s.id ∨ ids key
  | .remove id => fun key => key ≠ id ∧ ids key
  | .other => ids

def active (ids : Catalog) (v : View) (after : Option String) : Prop :=
  ∀ id, (v id ≠ none → ids id) ∧ (ids id → ¬Pages.later after id → v id ≠ none)

def complete (ids : Catalog) (v : View) : Prop :=
  ∀ id, v id ≠ none ↔ ids id

theorem reset (ids : Catalog) : active ids empty none := by
  simp [active, empty, Pages.later]

theorem publication (ids : Catalog) (v : View) (after : Option String)
    (ok : active ids v after) (m : Mutation) :
    active (mutate ids m) (apply v m) after := by
  intro id
  have own := ok id
  cases m <;> simp [mutate, apply, insert] <;> grind

theorem live (ids : Catalog) (v : View) (ok : complete ids v) (m : Mutation) :
    complete (mutate ids m) (apply v m) := by
  intro id
  have own := ok id
  cases m <;> simp [mutate, apply, insert] <;> grind

def add (v : View) (xs : List Session) : View := xs.foldl insert v

theorem included (v : View) (xs : List Session) (id : String) :
    add v xs id ≠ none ↔ v id ≠ none ∨ id ∈ xs.map Session.id := by
  induction xs generalizing v with
  | nil => simp [add]
  | cons s xs ih =>
    change add (insert v s) xs id ≠ none ↔ _
    rw [ih]
    simp [insert]
    grind

def catalog (rows : Pages.Registry) : Catalog := fun id => id ∈ Pages.ids rows

theorem page (rows : Pages.Registry) (ordered : Pages.Ordered rows)
    (size : Session → Nat) (count budget : Nat) (positive : 0 < count)
    (v : View) (after : Option String) (ok : active (catalog rows) v after) :
    let p := Pages.list size count budget rows after
    let result := add v p.sessions
    match p.next with
    | some k => active (catalog rows) result (some k)
    | none => complete (catalog rows) result := by
  intro p result
  have best := Pages.bounds size count budget rows after
  have resumeAt := Pages.resume size count budget best (Pages.ascending _ _ ordered) positive
  have tail := Pages.remaining rows ordered after
  cases step : p.next with
  | none =>
    rw [show (Pages.list size count budget rows after).next = none from step] at resumeAt
    intro id
    have before := ok id
    unfold catalog at before ⊢
    rw [show result = add v p.sessions from rfl, included, show p.sessions = _ from resumeAt, tail, List.mem_filter]
    grind
  | some k =>
    have divided := (Pages.advance size count budget rows rows ordered ordered rfl after positive k step).2.2.1
    rw [tail, Pages.remaining rows ordered] at divided
    intro id
    have before := ok id
    have both := congrArg (fun xs => id ∈ xs) divided
    simp only [List.mem_append, List.mem_filter, eq_iff_iff] at both
    unfold catalog at before ⊢
    rw [show result = add v p.sessions from rfl]
    change (_ → _) ∧ (_ → _ → _)
    simp only [included]
    unfold p
    grind

end V2.Refresh

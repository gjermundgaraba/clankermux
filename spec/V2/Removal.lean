import V2.Program

namespace V2.Program

def beneath (root id : String) : Bool :=
  root.isEmpty || id == root || (root.toList ++ ['/']).isPrefixOf id.toList

def discard (t : Table) (select : Reported → Bool) : List String × Table :=
  ((t.rows.filter select).map (·.record.id), { t with rows := t.rows.filter (!select ·) })

def clear (t : Table) (id : String) := discard t (fun row => beneath id row.record.id)

def dropTransient (t : Table) := discard t (fun row => transient row.record.state)

theorem rootClear (t : Table) :
    clear t "" = (t.rows.map (·.record.id), ⟨t.tick, []⟩) := by
  simp [clear, discard, beneath, String.isEmpty]
  rw [List.filter_eq_self.mpr (by simp)]

theorem clearBoundary :
    beneath "tool" "tool" ∧ beneath "tool" "tool/task/1" ∧
    !beneath "tool" "tools" ∧ !beneath "tool" "other/tool" := by decide

theorem survivors (t : Table) (select : Reported → Bool) (r : Reported) :
    r ∈ (discard t select).2.rows ↔ r ∈ t.rows ∧ select r = false := by
  simp [discard]

theorem transientOnce (t : Table) :
    dropTransient (dropTransient t).2 = ([], (dropTransient t).2) := by
  simp [dropTransient, discard, List.filter_filter]

def older (a b : Reported) : Reported := if b.tick < a.tick then b else a

def oldest : List Reported → Option Reported
  | [] => none
  | x :: xs => some (xs.foldl older x)

def evict (t : Table) (new : Bool) (max : Nat) : Option String × Table :=
  if new && max < t.rows.length then
    match oldest t.rows with
    | none => (none, t)
    | some victim =>
      (some victim.record.id, { t with rows := t.rows.filter (·.record.id != victim.record.id) })
  else (none, t)

private theorem least (r : Reported) (xs : List Reported) :
    let winner := xs.foldl older r
    winner ∈ r :: xs ∧ ∀ x ∈ r :: xs, winner.tick ≤ x.tick := by
  induction xs generalizing r with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨mem, min⟩ := ih (older r y)
    simp only [List.mem_cons, List.foldl_cons] at *
    unfold older at *
    split <;> simp_all <;> grind

theorem evictionOldest (t : Table) (max : Nat) (over : max < t.rows.length) :
    ∃ r ∈ t.rows, (∀ x ∈ t.rows, r.tick ≤ x.tick) ∧
      evict t true max = (some r.record.id,
        { t with rows := t.rows.filter (·.record.id != r.record.id) }) := by
  simp [evict, over]
  cases h : t.rows with
  | nil => simp [h] at over
  | cons x xs => exact ⟨_, (least x xs).1, (least x xs).2, rfl⟩

theorem noEviction (t : Table) (max : Nat) (new : Bool)
    (safe : new = false ∨ t.rows.length ≤ max) : evict t new max = (none, t) := by
  rcases safe with h | h
  · simp [evict, h]
  · simp [evict, Nat.not_lt_of_ge h]

end V2.Program

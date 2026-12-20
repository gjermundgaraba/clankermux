import V2.Status

namespace V2.Program

structure Table where
  tick : Nat
  rows : List Reported
  deriving DecidableEq, Repr

def ackable : ProgramState → Bool
  | .done | .error => true
  | _ => false

def hasMark (record : StatusRecord) : Prop :=
  record.seen.isSome = ackable record.state

def target (ids : Option (List String)) (r : StatusRecord) : Bool :=
  ackable r.state && r.seen == some false && ids.all (·.contains r.id)

def mark (r : StatusRecord) : StatusRecord := { r with seen := some true }

def update (ids : Option (List String)) (r : Reported) : Reported :=
  if target ids r.record then { r with record := mark r.record } else r

def acked (ids : Option (List String)) (rows : List Reported) : List StatusRecord :=
  (rows.filter (target ids ·.record)).map (mark ·.record)

def ack (ids : Option (List String)) (rows : List Reported) : List StatusChange × List Reported :=
  ((acked ids rows).map (.changed · .ack), rows.map (update ids))

theorem noFreshReport (ids : Option (List String)) (rows : List Reported) :
    ((ack ids rows).2.map Reported.tick, (ack ids rows).2.map (·.record.id)) =
      (rows.map Reported.tick, rows.map (·.record.id)) := by
  simp only [ack, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro row _ <;>
    simp [Function.comp, update, mark] <;> split <;> rfl

theorem ackOnce (ids : Option (List String)) (rows : List Reported) :
    ack ids (ack ids rows).2 = ([], (ack ids rows).2) := by
  have no (row : Reported) : target ids (update ids row).record = false := by
    unfold update
    split
    · simp [mark, target]
    · simpa using ‹¬ target ids row.record = true›
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [ack, acked, List.map_cons, List.filter_cons, no, Bool.false_eq_true,
      ↓reduceIte, update.eq_1 (ids := ids) (r := update ids row)] at *
    exact congrArg (fun p : List StatusChange × List Reported => (p.1, update ids row :: p.2)) ih

def transient : ProgramState → Bool
  | .working | .blocked => true
  | _ => false

def put (row : Reported) : List Reported → List Reported
  | [] => [row]
  | current :: rest =>
    match compare row.record.id current.record.id with
    | .lt => row :: current :: rest
    | .eq => row :: rest
    | .gt => current :: put row rest

def store (t : Table) (r : StatusRecord) : Table :=
  ⟨t.tick + 1, put ⟨r, t.tick + 1⟩ t.rows⟩

def removed (ids : List String) (why : StatusReason) : List StatusChange :=
  if ids.isEmpty then [] else [.removed ids why]

def restored (rs : List StatusRecord) : Table :=
  (rs.filter (!transient ·.state)).foldl store ⟨0, []⟩

def load (rs : List StatusRecord) : List StatusChange × Table :=
  (removed ((rs.filter (transient ·.state)).map (·.id)) .restore, restored rs)

def validLoad (limit : Nat) (rs : List StatusRecord) (t : Table) : Prop :=
  t = (load rs).2 ∧ t.rows.length ≤ limit

theorem stored (t : Table) (r : StatusRecord) :
    (store t r).rows.find? (·.record.id == r.id) = some ⟨r, t.tick + 1⟩ := by
  cases t with
  | mk n rows =>
    induction rows with
    | nil => simp [store, put]
    | cons x xs ih =>
      simp only [store, put] at ih ⊢
      split
      · simp
      · simp
      · have ne : x.record.id ≠ r.id := by
          intro e
          simp [e] at *
        simpa [ne] using ih

theorem restoredLimit (limit : Nat) (rs : List StatusRecord)
    (fit : (rs.filter (!transient ·.state)).length ≤ limit) :
    validLoad limit rs (load rs).2 := by
  have bound (r : Reported) (rows : List Reported) : (put r rows).length ≤ rows.length + 1 := by
    induction rows with
    | nil => simp [put]
    | cons x xs ih =>
      simp only [put]; split <;> simp <;> omega
  have run (input : List StatusRecord) (t : Table) :
      (input.foldl store t).rows.length ≤ t.rows.length + input.length := by
    induction input generalizing t with
    | nil => simp
    | cons x xs ih =>
      have h := ih (store t x)
      have add := bound ⟨x, t.tick + 1⟩ t.rows
      simp only [List.foldl_cons, List.length_cons]
      simp only [store] at h ⊢
      omega
  exact ⟨rfl, Nat.le_trans (run _ _) (by simpa using fit)⟩

end V2.Program

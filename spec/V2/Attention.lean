import V2.Program

namespace V2.Program

def parent : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
    match parent cs with
    | some rest => some (c :: rest)
    | none => if c = '/' then some [] else none

theorem segment {cs p : List Char} (cut : parent cs = some p) :
    ∃ tail, '/' ∉ tail ∧ cs = p ++ '/' :: tail := by
  induction cs generalizing p with
  | nil => contradiction
  | cons c cs ih =>
    rw [parent] at cut
    cases eq : parent cs with
    | some xs =>
      obtain ⟨ys, no, split⟩ := ih eq
      simp [eq] at cut
      exact ⟨ys, no, by rw [← cut, split]; rfl⟩
    | none =>
      have no : '/' ∉ cs := by
        clear ih cut
        induction cs with
        | nil => simp
        | cons x xs ih =>
          rw [parent] at eq
          split at eq
          · contradiction
          · split at eq
            · contradiction
            · simp_all [eq_comm]
      simp [eq] at cut
      exact ⟨cs, no, by simp [cut]⟩

def ancestors (cs : List Char) : List String :=
  match _h : parent cs with
  | none => []
  | some p => String.ofList p :: ancestors p
termination_by cs.length
decreasing_by
  obtain ⟨_, _, split⟩ := segment _h
  rw [split, List.length_append]
  simp

def lookupApp (rows : List Reported) (key : String) : Option String :=
  (rows.find? (·.record.id == key)).bind (·.record.app)

def app (rows : List Reported) (r : StatusRecord) : Option String :=
  r.app.orElse fun _ =>
    ((ancestors r.id.toList ++ (if r.id.isEmpty then [] else [""])).findSome? (lookupApp rows))

def resolve (rows : List Reported) (r : StatusRecord) : StatusRecord :=
  {r with app := app rows r}

def resolvedReports (rows : List Reported) : List Reported :=
  rows.map fun r => {r with record := resolve rows r.record}

theorem resolvedAck (ids : Option (List String)) (rows : List Reported) :
    resolvedReports (Program.ack ids rows).2 = (resolvedReports rows).map (update ids) := by
  have apps : lookupApp (rows.map (update ids)) = lookupApp rows := by
    funext key
    have same : (fun r : Reported => r.record.id == key) ∘ update ids =
        (fun r => r.record.id == key) := by
      funext r
      simp only [Function.comp_apply, update]
      split <;> rfl
    simp only [lookupApp, List.find?_map, same]
    cases rows.find? (·.record.id == key) with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, update]
      split <;> rfl
  simp only [resolvedReports, Program.ack, List.map_map]
  apply List.map_congr_left
  intro r _
  have same : target ids (resolve rows r.record) = target ids r.record := rfl
  simp only [Function.comp_apply, update, same]
  by_cases h : target ids r.record <;> simp [h, resolve, app, apps, mark]

def resolved (rows : List Reported) : List StatusRecord :=
  (rows.filter (·.tick > 0)).map (fun x => resolve rows x.record)

def reportOrder (x y : Reported) : Bool := x.tick ≤ y.tick

def all (rows : List Reported) : List StatusRecord :=
  (rows.mergeSort reportOrder).map Reported.record

theorem reportSorted (rows : List Reported) :
    (rows.mergeSort reportOrder).Perm rows ∧
    (rows.mergeSort reportOrder).Pairwise (fun x y => x.tick ≤ y.tick) := by
  have sorted := List.pairwise_mergeSort (le := reportOrder)
    (fun a b c h k => by simp only [reportOrder, decide_eq_true_eq] at *; omega)
    (fun a b => by simp [reportOrder]; omega) rows
  exact ⟨List.mergeSort_perm .., by simpa [reportOrder] using sorted⟩

theorem inspectOrder (rows : List Reported) (positive : ∀ r ∈ rows, 0 < r.tick) :
    (resolved rows).map StatusRecord.id = rows.map (·.record.id) := by
  unfold resolved
  rw [List.filter_eq_self.mpr (fun r mem => decide_eq_true (positive r mem))]
  exact List.map_map

def urgency (r : StatusRecord) : Option Nat :=
  match r.state with
  | .blocked => some 0
  | .error => if r.seen == some true then none else some 1
  | .done => if r.seen == some true then none else some 2
  | .working => some 3
  | .idle => none

def depth (id : String) := if id.isEmpty then 0 else id.toList.count '/' + 1

structure Rank where
  urgency : Nat
  depth : Nat
  tick : Nat
  deriving DecidableEq, Repr

def rank (r : Reported) : Option (StatusRecord × Rank) :=
  (urgency r.record).map (fun u => (r.record, ⟨u, depth r.record.id, r.tick⟩))

def Prefers (a b : Rank) : Prop :=
  a.urgency < b.urgency ∨ a.urgency = b.urgency ∧
    (a.depth < b.depth ∨ a.depth = b.depth ∧ a.tick ≥ b.tick)

instance (a b : Rank) : Decidable (Prefers a b) := by unfold Prefers; infer_instance

abbrev Ranked := StatusRecord × Rank

def best : List Ranked → Option Ranked
  | [] => none
  | x :: xs => match best xs with
    | none => some x
    | some y => some (if Prefers x.2 y.2 then x else y)

theorem winner (xs : List Ranked) :
    match best xs with
    | none => xs = []
    | some x => x ∈ xs ∧ ∀ y ∈ xs, Prefers x.2 y.2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [best]
    cases h : best xs with
    | none =>
      rw [h] at ih
      simp [show xs = [] from ih, Prefers]
    | some y =>
      rw [h] at ih
      obtain ⟨mem, wins⟩ := ih
      by_cases prefer : Prefers x.2 y.2
      · simp only [ite_eq_left prefer, List.mem_cons, true_or, true_and]
        rintro z (rfl | present)
        · simp [Prefers]

        have := wins z present
        unfold Prefers at *
        omega
      · simp only [ite_eq_right prefer, List.mem_cons, mem, or_true, true_and]
        rintro z (rfl | present)
        · unfold Prefers at *; omega
        · exact wins z present

def focus (rows : List Reported) (r : StatusRecord) : Attention :=
  ⟨r.state, r.kind, app rows r, r.msg, r.id⟩

def attention (rows : List Reported) : Option Attention :=
  (best (rows.filterMap rank)).map (fun x => focus rows x.1)

end V2.Program

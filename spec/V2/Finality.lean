namespace V2

inductive StreamFrame where
  | output | resized | exited
  deriving DecidableEq

inductive Phase where
  | streaming | exited
  deriving DecidableEq

def initial : Phase := .streaming

def step : Phase → StreamFrame → Option Phase
  | .streaming, .output | .streaming, .resized => some .streaming
  | .streaming, .exited => some .exited
  | .exited, _ => none

def run (p : Phase) : List StreamFrame → Option Phase
  | [] => some p
  | f :: fs => (step p f).bind fun q => run q fs

def validStream (frames : List StreamFrame) : Prop :=
  (run initial frames).isSome = true

theorem run_append (p : Phase) (xs ys : List StreamFrame) :
    run p (xs ++ ys) = (run p xs).bind (fun q => run q ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons f fs ih => cases p <;> cases f <;> simp [run, step, ih]

theorem exitIsFinal {before after : List StreamFrame}
    (h : validStream (before ++ .exited :: after)) : after = [] := by
  unfold validStream at h
  rw [run_append] at h
  cases after with
  | nil => rfl
  | cons f fs =>
    cases he : run initial before with
    | none => simp [he] at h
    | some p => cases p <;> simp [he, run, step] at h

theorem validStream_of_exitIsFinal {frames : List StreamFrame}
    (h : ∀ before after, frames = before ++ .exited :: after → after = []) :
    validStream frames := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
    have tail := ih fun a b eq => h (f :: a) b (by simp [eq])
    cases f with
    | exited => rw [h [] fs rfl]; rfl
    | output | resized => exact tail

inductive Start where
  | fresh | bootstrap | ended | resume

inductive Observation where
  | opened (mode : Start)
  | output (text : String)
  | resized (cols rows : Nat)
  | exited (code : Int)
  | closed | snapshot | snapshotEnd | gap | rejected | notRunning | disconnect

def project : Observation → Option StreamFrame
  | .output _ => some .output
  | .resized .. => some .resized
  | .exited _ => some .exited
  | .opened _ | .closed | .snapshot | .snapshotEnd | .gap
  | .rejected | .notRunning | .disconnect => none

structure Event where
  observation : Observation
  connection : Nat
  channel : Nat

abbrev FirstBad.Key := Nat × Nat

def FirstBad.check (prior : FirstBad.Key → Phase) (start : Nat) (events : List Event) : Option Nat := Id.run do
  let mut phases := prior
  for event in events, i in start...* do
    let key := (event.connection, event.channel)
    let next ← match event.observation with
      | .opened _ => pure initial
      | other =>
        let some f := project other | continue
        let some q := step (phases key) f | return some i
        pure q
    phases := fun k => if k = key then next else phases k
  return none

def firstBad (batches : List (List Event)) : Option Nat :=
  FirstBad.check (fun _ => initial) 0 batches.flatten

end V2

import V2.Shutdown

namespace V2.Parking

structure Timing where
  interval : Nat
  quiet : Nat
  gap : Nat
  busy : Nat

def second : Nat := 1000000000

def defaults : Timing := ⟨300 * second, 2 * second, 5 * second, 30 * second⟩

structure Changes where
  first : Nat
  latest : Nat

structure Schedule where
  pending : Option Changes
  started : Option Nat

def clean : Schedule := ⟨none, none⟩

def touch (s : Schedule) (now : Nat) : Schedule :=
  let first := (s.pending.map Changes.first).getD now
  {s with pending := some ⟨first, now⟩}

theorem activity (s : Schedule) (first : Nat) (xs : List Nat) (last : Nat) :
    touch (xs.foldl touch (touch s first)) last =
      {s with pending := some ⟨(s.pending.map Changes.first).getD first, last⟩} := by
  induction xs generalizing first s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    rfl

def due (p : Timing) (c : Changes) (started : Option Nat) : Nat :=
  let byActivity := min (c.first + p.busy) (c.latest + p.quiet)
  match started with
  | none => byActivity
  | some t => max (t + p.gap) byActivity

theorem earliest (p : Timing) (c : Changes) (started : Option Nat) (now : Nat) :
    due p c started ≤ now ↔
      (c.latest + p.quiet ≤ now ∨ c.first + p.busy ≤ now) ∧
      ∀ t ∈ started, t + p.gap ≤ now := by
  cases started <;> simp [due] <;> omega

theorem defaultBounds (c : Changes) (started : Option Nat)
    (ordered : c.first ≤ c.latest) (prior : ∀ t ∈ started, t ≤ c.first) :
    due defaults c started ≤ c.first + 30 * second ∧
    due defaults c started ≤ c.latest + 5 * second ∧
    ((∀ t ∈ started, t + 5 * second ≤ c.latest) →
      due defaults c started ≤ c.latest + 2 * second) := by
  cases started <;> simp [due, defaults, second] at * <;> omega

inductive Poll where
  | stop
  | wait
  | sleep (deadline : Nat)
  | request

def poll (p : Timing) (running : Bool) (s : Schedule) (now : Nat) : Poll :=
  if running then
    match s.pending with
    | none => .wait
    | some c =>
      let deadline := due p c s.started
      if deadline ≤ now then .request else .sleep deadline
  else .stop

def periodic (running : Bool) : Bool := running

def admit (stopping changedOnly : Bool) (s : Schedule) : Bool :=
  Shutdown.routineSave stopping changedOnly s.pending.isSome

theorem requestAdmitted (p : Timing) (s : Schedule) (now : Nat)
    (req : poll p true s now = .request) : admit false true s = true := by
  cases h : s.pending <;> simp [poll, h, admit, Shutdown.routineSave] at *

def timely (p : Timing) (s : Schedule) (now : Nat) : Prop :=
  ∃ c ∈ s.pending, (c.latest + p.quiet ≤ now ∨ c.first + p.busy ≤ now) ∧
    ∀ t ∈ s.started, t + p.gap ≤ now

theorem sameSchedule (p : Timing) (s : Schedule) (wake start : Nat)
    (req : poll p true s wake = .request) (clock : wake ≤ start) :
    timely p s start := by
  cases h : s.pending with
  | none => simp [poll, h] at req
  | some c =>
    simp [poll, h] at req
    exact ⟨c, h, (earliest p c s.started start).mp (Nat.le_trans req clock)⟩

def periodicAt (p : Timing) (origin index : Nat) : Nat :=
  origin + (index + 1) * p.interval

theorem everyFiveMinutes (origin index : Nat) :
    periodicAt defaults origin (index + 1) =
      periodicAt defaults origin index + 5 * 60 * second := by
  simp [periodicAt, defaults, second]
  omega

inductive Action where
  | skip
  | delete
  | metadata
  | pair

def beginSave (managed loaded : Bool) (s : Schedule) (now : Nat) : Action × Schedule :=
  let cleared := {s with pending := none}
  if managed then (.skip, cleared)
  else if loaded then (if s.pending.isSome then .metadata else .skip, cleared)
  else (.pair, ⟨none, some now⟩)

def finalSave (request : Shutdown.Save) (managed loaded : Bool) (s : Schedule) (now : Nat) :
    Action × Schedule :=
  match request with
  | .remove => (.delete, s)
  | .parkLocked => beginSave managed loaded s now

theorem neverManaged (loaded : Bool) (s : Schedule) (now : Nat) :
    (beginSave true loaded s now).1 = .skip ∧
    (finalSave .parkLocked true loaded s now).1 = .skip := by
  constructor <;> rfl

inductive Update where
  | label
  | ack (changedIds : List String)

def changed : Update → Bool
  | .label => true
  | .ack ids => !ids.isEmpty

def edit (stopping changed gone running : Bool) (s : Schedule) (now : Nat) :
    Option (Bool × Schedule) :=
  if stopping then none
  else if changed && !gone then some (!running, touch s now)
  else some (false, s)

def rewritten (success : Bool) (s : Schedule) (now : Nat) : Schedule :=
  if success then s else touch s now

theorem editFinal (loaded running : Bool) (s : Schedule) (now stop : Nat) :
    ∃ immediate next, edit false true false running s now = some (immediate, next) ∧
      immediate = !running ∧
      (finalSave .parkLocked false loaded next stop).1 = (if loaded then .metadata else .pair) := by
  exact ⟨!running, touch s now, rfl, rfl, by cases loaded <;> rfl⟩

theorem metadataRetry (s : Schedule) (failed stop : Nat) :
    (finalSave .parkLocked false true (rewritten false s failed) stop).1 = .metadata := by
  rfl

def generation (millis : Int) (last : Nat) : Nat :=
  max (last + 1) millis.toNat

theorem leastGeneration (millis : Int) (last n : Nat) :
    generation millis last ≤ n ↔ last < n ∧ millis ≤ (n : Int) := by
  unfold generation
  omega

inductive Capture (Bytes File Error : Type) where
  | skipped
  | failed (error : Error)
  | ready (bytes : Bytes) (file : File)

inductive Completion (α : Type) where
  | skip
  | remove
  | warn (error : α)
  | saved

structure Finish (Bytes File Error : Type) where
  write : Option (File × Nat × Bytes)
  last : Nat
  completion : Completion Error

def captured {Bytes File Error : Type} (last : Nat) (millis : Int) (taken : Capture Bytes File Error)
    (writeError : Option Error) (gone : Bool) : Finish Bytes File Error :=
  match taken with
  | .skipped => ⟨none, last, .skip⟩
  | .failed error => ⟨none, last, if gone then .remove else .warn error⟩
  | .ready bytes file =>
    let next := generation millis last
    let outcome := writeError.elim Completion.saved Completion.warn
    ⟨some (file, next, bytes), next, if gone then .remove else outcome⟩

theorem writesOnlyReady {Bytes File Error : Type} (last : Nat) (millis : Int) (taken : Capture Bytes File Error)
    (err : Option Error) (gone : Bool) :
    (captured last millis taken err gone).write.isSome = true ↔
      ∃ bytes file, taken = .ready bytes file := by
  cases taken <;> simp [captured]

end V2.Parking

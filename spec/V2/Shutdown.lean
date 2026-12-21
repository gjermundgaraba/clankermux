import V2.Admission
import V2.Launch
import V2.Lifecycle

namespace V2.Shutdown
open Lifecycle

inductive Group where
  | launches | attachments | connections
  deriving DecidableEq, Repr

inductive Op where
  | close (group : Group)
  | cancelCommands
  | drainLaunches
  | awaitCommands (nanoseconds : Nat)
  | spawnParks
  | joinParks
  | closeTerminals
  | drain (group : Group) (nanoseconds : Nat)
  | cancelServer
  | unlock
  deriving DecidableEq, Repr

def order : List Op :=
  [.close .launches, .cancelCommands, .drainLaunches, .awaitCommands 7000000000,
   .spawnParks, .joinParks, .closeTerminals, .close .attachments, .drain .attachments 2000000000,
   .cancelServer, .close .connections, .drain .connections 2000000000, .unlock]

inductive LaunchState where
  | preparing | failed | registered
  deriving DecidableEq, Repr

def LaunchState.outstanding : LaunchState → Bool
  | .preparing => true
  | _ => false

def requestingStop (parent child : Bool) := parent || child

def watchers (slots : List Slot) := slots.filterMap channel

def terminals (slots : List Slot) := slots.filterMap Slot.screen

inductive Poll where
  | returned | closed | expired | pending
  deriving DecidableEq, Repr

structure ResultWait where
  settled : List (Nat × Bool)
  remaining : List Nat
  timedOut : Bool
  deriving DecidableEq, Repr

def ResultWait.finished (r : ResultWait) := r.remaining.isEmpty || r.timedOut

def results (observe : Nat → Poll) : List (Nat × Option Log.Completion) → ResultWait
  | [] => ⟨[], [], false⟩
  | (k,initial) :: rest =>
    match if initial.isSome then Poll.returned else observe k with
    | .returned =>
      let r := results observe rest
      { r with settled := (k,true) :: r.settled }
    | .closed =>
      let r := results observe rest
      { r with settled := (k,false) :: r.settled }
    | .expired => ⟨[], k :: rest.map Prod.fst, true⟩
    | .pending => ⟨[], k :: rest.map Prod.fst, false⟩

inductive Save where
  | remove | parkLocked
  deriving DecidableEq, Repr

def finalSave (t : Terminal) : Save := if t.gone then .remove else .parkLocked

inductive Notice where
  | stopping | hup
  deriving DecidableEq, Repr

def closeCalls (t : Terminal) : List Notice :=
  .stopping :: if t.running then [.hup] else []

inductive Worker where
  | pending (locked : Option Terminal)
  | returned (locked : Terminal)
  | failed (locked : Option Terminal)
  deriving DecidableEq, Repr

def Worker.joined : Worker → Option Bool
  | .pending _ => none
  | .returned _ => some true
  | .failed _ => some false

def Worker.action : Worker → Option Save
  | .pending t | .failed t => t.map finalSave
  | .returned t => some (finalSave t)

inductive Drain where
  | ready | expired | pending
  deriving DecidableEq, Repr

def Drain.finished (d : Drain) := d != .pending

structure Inputs where
  admissions : List LaunchState
  commands : List Slot
  poll : Nat → Poll
  parkSnapshot : List Slot
  worker : Nat → Worker
  closeSnapshot : List Slot
  atClose : Nat → Terminal
  attachments : Drain
  connections : Drain
  tracker : Admission.Wait

def jobs (i : Inputs) := (terminals i.parkSnapshot).map fun k => (k, i.worker k)

def closeBatch (i : Inputs) := (terminals i.closeSnapshot).map fun k => (k, closeCalls (i.atClose k))

def launchesDone (i : Inputs) := !i.admissions.any LaunchState.outstanding

def advance (i : Inputs) : Op → Bool
  | .drainLaunches => launchesDone i && i.tracker.ready
  | .awaitCommands _ => (results i.poll (watchers i.commands)).finished
  | .joinParks => (jobs i).all fun (_,w) => w.joined.isSome
  | .drain .attachments _ => i.attachments.finished
  | .drain .connections _ => i.connections.finished
  | _ => true

def trace (i : Inputs) : List Op → List Op
  | [] => []
  | op :: rest => op :: if advance i op then trace i rest else []

def routineSave (stopping changed dirty : Bool) := !stopping && (!changed || dirty)

def stale {α : Type} [DecidableEq α] (marked : Bool) (held : α) (current : Option α) : Bool :=
  marked && current != some held

def parkTarget {α : Type} [DecidableEq α] (admitted marked : Bool) (held : α) (current : Option α) :=
  if admitted && !stale marked held current then some held else none

theorem routineTarget {α : Type} [DecidableEq α] (admitted marked : Bool)
    (held : α) (current : Option α) :
    parkTarget admitted marked held current =
      if admitted ∧ (marked → current = some held) then some held else none := by
  cases admitted <;> cases marked <;> by_cases h : current = some held <;> simp [parkTarget, stale, h]

theorem admissionClosed (cfg : Launch.Config) (r : Launch.Request) (id : String)
    (cwd : Option String) (env : Launch.Env) :
    Launch.admit cfg true id r cwd env =
      .error (if r.kind.managed && !cfg.logging then .invalidRequest else .internal) := by
  simp [Launch.admit, Launch.prepare]
  split <;> simp_all

theorem runWithoutLog (cfg : Launch.Config) (id : String)
    (argv : List String) (interactive : Bool) (cwd : Option String) (env : Launch.Env)
    (disabled : cfg.logging = false) :
    Launch.admit cfg true id (.run argv interactive) cwd env = .error .invalidRequest ∧
    Launch.admit cfg true id (.run argv interactive) cwd env ≠ .error .internal := by
  cases interactive <;> simp [admissionClosed, Launch.Request.kind, Launch.commandKind,
    Launch.Kind.managed, disabled]

theorem inheritedCancellation (before : Bool) :
    requestingStop true before = true ∧ requestingStop true false = true := by simp [requestingStop]

theorem admittedLaunches (i : Inputs) :
    launchesDone i ↔
      ∀ state ∈ i.admissions, state = .failed ∨ state = .registered := by
  simp [launchesDone]
  apply forall_congr'
  intro state
  cases state <;> simp [LaunchState.outstanding]

theorem fullBarrier (i : Inputs) (ordered : i.tracker.Ordered)
    (passed : advance i .drainLaunches) :
    (∀ state ∈ i.admissions, state = .failed ∨ state = .registered) ∧
      ∃ r ∈ i.tracker.returned, i.tracker.cut ≤ r ∧
        ∀ a ∈ i.tracker.attempts, a.Admitted i.tracker.closed → a.Settled i.tracker.cut := by
  obtain ⟨launches, tracker⟩ := Bool.and_eq_true_iff.mp passed
  exact ⟨(admittedLaunches i).mp launches, Admission.afterWait i.tracker ordered tracker⟩

theorem watchOrder (observe : Nat → Poll) (xs : List (Nat × Option Log.Completion)) :
    let r := results observe xs
    r.settled.map Prod.fst ++ r.remaining = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨k,init⟩ := hd
    simp only [results, List.map_cons]
    split <;> simp_all

def Settled (observe : Nat → Poll) (xs : List (Nat × Option Log.Completion)) : Prop :=
  ∀ k, (k, none) ∈ xs → observe k = .returned ∨ observe k = .closed

def receipt (observe : Nat → Poll) (x : Nat × Option Log.Completion) : Nat × Bool :=
  (x.1, x.2.isSome || observe x.1 == .returned)

theorem sharedDeadline (observe : Nat → Poll) (k : Nat)
    (prior later : List (Nat × Option Log.Completion))
    (ready : Settled observe prior)
    (stop : observe k = .pending ∨ observe k = .expired) :
    results observe (prior ++ (k, none) :: later) =
      ⟨prior.map (receipt observe), k :: later.map Prod.fst, observe k == .expired⟩ := by
  induction prior with
  | nil => rcases stop with h|h <;> simp [results, h]
  | cons x xs ih =>
    have tail := ih (fun j hj => ready j (List.mem_cons_of_mem _ hj))
    obtain ⟨j, _|c⟩ := x
    · rcases ready j (by simp) with h|h <;> simp [results, h, receipt, tail]
    · simp [results, receipt, tail]

theorem alreadyPublished (observe : Nat → Poll) (k : Nat) (c : Log.Completion)
    (xs : List (Nat × Option Log.Completion)) :
    let r := results observe xs
    results observe ((k, some c) :: xs) = {r with settled := (k,true) :: r.settled} := by
  simp [results]

theorem firstTimeout (observe : Nat → Poll) (k : Nat) (xs : List (Nat × Option Log.Completion))
    (expired : observe k = .expired) :
    results observe ((k, none) :: xs) = ⟨[],k :: xs.map Prod.fst,true⟩ := by
  simp [results, expired]

theorem closingWatch (observe : Nat → Poll) (k : Nat) (xs : List (Nat × Option Log.Completion))
    (closed : observe k = .closed) :
    let r := results observe xs
    results observe ((k, none) :: xs) = {r with settled := (k,false) :: r.settled} := by
  simp [results, closed]

theorem blockedLaunch (i : Inputs) (held : .preparing ∈ i.admissions) :
    trace i order = [.close .launches, .cancelCommands, .drainLaunches] := by
  have h : i.admissions.any LaunchState.outstanding = true := List.any_eq_true.mpr ⟨_,held,rfl⟩
  simp [trace, order, advance, launchesDone, h]

theorem blockedAdmission (i : Inputs) (pending : i.tracker.ready = false) :
    trace i order = [.close .launches, .cancelCommands, .drainLaunches] := by
  simp [trace, order, advance, pending]

theorem blockedWatch (i : Inputs) (k : Nat) (xs : List (Nat × Option Log.Completion))
    (waiting : watchers i.commands = (k,none) :: xs) (poll : i.poll k = .pending) :
    .spawnParks ∉ trace i order := by
  have h : advance i (.awaitCommands 7000000000) = false := by
    simp [advance, waiting, results, poll, ResultWait.finished]
  simp only [order, trace, h]
  simp [advance, launchesDone]
  repeat' first | split | simp

theorem blockedJoin (i : Inputs) (k : Nat) (h : k ∈ terminals i.parkSnapshot)
    (waiting : (i.worker k).joined = none) :
    .closeTerminals ∉ trace i order ∧ .unlock ∉ trace i order := by
  have halt : advance i .joinParks = false := by
    simp [advance, jobs]
    exact ⟨k, h, waiting⟩
  simp only [order, trace, halt]
  simp [advance]
  repeat' first | split | simp

theorem barriers (i : Inputs) :
    .unlock ∈ trace i order ↔
      (¬ i.admissions.any LaunchState.outstanding) ∧ i.tracker.ready ∧
      (results i.poll (watchers i.commands)).finished ∧
      (∀ k ∈ terminals i.parkSnapshot, (i.worker k).joined.isSome) ∧
      i.attachments.finished ∧ i.connections.finished := by
  simp [order, trace, advance, launchesDone, jobs]
  repeat' first | split | simp_all
  simp [and_assoc]

theorem unlocked (i : Inputs) (ordered : i.tracker.Ordered) (unlock : .unlock ∈ trace i order)
    (a : Admission.Attempt) (member : a ∈ i.tracker.attempts) (pos : Nat)
    (later : i.tracker.cut ≤ pos) (held : a.held pos) :
    i.tracker.cut < a.parent.taken ∧ ¬a.Admitted i.tracker.closed ∧
      a.busy = none ∧ a.child = none := by
  have ready := ((barriers i).mp unlock).2.1
  simp [Admission.Wait.ready] at ready
  exact Admission.laterToken a _ _ pos (ordered a member) ready.1.1 (ready.1.2 a member) later held

theorem failedJoins (i : Inputs) (done : ∀ k ∈ terminals i.parkSnapshot, (i.worker k).joined = some false) :
    advance i .joinParks = true := by
  simp [advance, jobs]
  intro k hk
  simp [done k hk]

theorem attempted (w : Worker) (normal : w.joined = some true) :
    ∃ t, w = .returned t ∧ w.action = some (finalSave t) := by
  cases w <;> simp [Worker.joined, Worker.action] at *

theorem exampleTimeout :
    let job : Job := ⟨1,true,7,none⟩
    let stale : Terminal := ⟨false,none,.keep,false⟩
    let live : Terminal := ⟨true,none,.keep,false⟩
    let i : Inputs := ⟨[.failed, .registered], [⟨none,some job⟩, ⟨none,some {job with watch := 8}⟩],
      fun k => if k = 7 then .closed else .expired, [⟨some 3,none⟩,⟨some 4,none⟩],
      fun k => .returned (if k = 3 then stale else live), [⟨some 4,none⟩], fun _ => live, .expired, .expired,
      ⟨8, [⟨.launch, ⟨0, some 2, some 3⟩, some 1, none, none⟩,
           ⟨.launch, ⟨4, some 6, some 7⟩, some 5, none, none⟩], 9, some 10⟩⟩
    results i.poll (watchers i.commands) = ⟨[(7,false)],[8],true⟩ ∧
      (jobs i).map Prod.fst = [3,4] ∧ closeBatch i = [(4,[.stopping,.hup])] ∧
      trace i order = order := by decide +kernel

end V2.Shutdown

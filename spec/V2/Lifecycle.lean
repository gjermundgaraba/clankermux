import V2.Log
import V2.SessionState

namespace V2.Lifecycle

structure Terminal where
  resident : Bool
  exitedAt : Option String
  onExit : OnExit
  removed : Bool
  deriving DecidableEq, Repr

def Terminal.status (t : Terminal) : Status :=
  Status.ofObservation t.resident t.exitedAt

def Terminal.running (t : Terminal) : Bool := t.status == .running

def Terminal.gone (t : Terminal) : Bool :=
  t.removed || (t.onExit == .remove && t.status == .exited)

theorem active (t : Terminal) : t.running ↔ t.resident ∧ t.exitedAt = none := by
  obtain ⟨a, b, _, _⟩ := t
  cases a <;> cases b <;> simp [Terminal.running, Terminal.status, Status.ofObservation]

structure Closed where
  terminal : Terminal
  exit : Exit
  history : History
  revision : Nat
  deriving DecidableEq, Repr

def close (t : Terminal) (revision : Nat) (h : History) (stamp : String) (e : Exit) : Closed :=
  ⟨{ t with exitedAt := some stamp }, e, h.mark (.exited e), revision + 1⟩

theorem closed (t : Terminal) (revision : Nat) (h : History) (stamp : String) (e : Exit) :
    let ended := close t revision h stamp e
    ended.terminal.status = .exited ∧ ended.terminal.running = false ∧
    ended.terminal.gone = (t.removed || t.onExit == .remove) ∧
    ended.history.cursor = ⟨h.cursor.offset, h.cursor.marker + 1⟩ ∧
    ended.history.markers.getLast? =
      some ⟨h.cursor.marker + 1, h.cursor.offset, .exited ended.exit⟩ := by
  simp [close, Terminal.status, Status.ofObservation, Terminal.gone, Terminal.running, History.mark, History.cursor]

structure Job where
  cancellation : Nat
  stopping : Bool
  watch : Nat
  result : Option Log.Completion
  deriving DecidableEq, Repr

structure Slot where
  screen : Option Nat
  managed : Option Job
  deriving DecidableEq, Repr

def vacant : Slot := ⟨none, none⟩

def standalone (handle : Nat) : Slot := ⟨some handle, none⟩

def command (screen : Option Nat) (token : Nat) (cancelled : Bool) (watch : Nat) : Slot :=
  ⟨screen, some ⟨token, cancelled, watch, none⟩⟩

def get (s : Slot) : Except ErrorCode Nat :=
  match s.screen with
  | some handle => .ok handle
  | none => .error .noSuchSession

def retire (s : Slot) : Option Nat × Slot :=
  let keep := s.managed.filter fun job => job.result.any (·.unsaved)
  (s.screen, ⟨none, keep⟩)

def stop (s : Slot) : Except ErrorCode Unit × Slot :=
  match s.managed with
  | none => (.error .noSuchSession, s)
  | some job =>
    let next := if job.result.isNone then { job with stopping := true } else job
    (.ok (), { s with managed := some next })

def channel (s : Slot) : Option (Nat × Option Log.Completion) :=
  s.managed.map fun j => (j.watch, j.result)

structure Poll where
  token : Nat
  initial : Option Log.Completion
  wait : Option (Nat × Bool)
  deriving Repr

def observe (s : Slot) (ms : Option Nat) (value : Option Log.Completion) : Option Poll :=
  (channel s).map fun (token, initial) =>
    let wait := match ms with
      | none | some 0 => none
      | some n => some (n * 1000000, value.isSome)
    ⟨token, initial, wait⟩

theorem pending (s : Slot) (id : Nat) (c : Option Log.Completion)
    (seen : channel s = some (id, c)) (n : Nat) :
    observe s (some (n + 1)) none = some ⟨id, c, some ((n + 1) * 1000000, false)⟩ ∧
    ∀ result, observe s (some (n + 1)) (some result) =
      some ⟨id, c, some ((n + 1) * 1000000, true)⟩ := by
  simp [observe, seen]

theorem plain (stopToken watch : Nat) (cancelled : Bool) :
    get (command none stopToken cancelled watch) = .error .noSuchSession ∧
    channel (command none stopToken cancelled watch) = some (watch, none) ∧
    stop (command none stopToken cancelled watch) = (.ok (), command none stopToken true watch) := by
  exact ⟨rfl, rfl, rfl⟩

theorem created (handle : Nat) :
    get (standalone handle) = .ok handle ∧ channel (standalone handle) = none ∧
    stop (standalone handle) = (.error .noSuchSession, standalone handle) := by
  exact ⟨rfl, rfl, rfl⟩

theorem hidden (s : Slot) : (retire s).2.screen = none := rfl

theorem stopPending (screen : Option Nat) (job : Job) (live : job.result = none) :
    stop ⟨screen, some job⟩ = (.ok (), ⟨screen, some { job with stopping := true }⟩) := by
  simp [stop, live]

theorem stopKnown (screen : Option Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) :
    stop ⟨screen, some job⟩ = (.ok (), ⟨screen, some job⟩) := by
  simp [stop, done]

theorem survives (screen : Option Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) (failure : c.unsaved = true) :
    retire ⟨screen, some job⟩ = (screen, ⟨none, some job⟩) := by
  simp [retire, Option.filter, done, failure]

theorem retires (screen : Option Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) (saved : c.unsaved = false) :
    retire ⟨screen, some job⟩ = (screen, vacant) := by
  simp [retire, Option.filter, done, saved, vacant]

theorem once (s : Slot) : retire (retire s).2 = (none, (retire s).2) := by
  obtain ⟨screen, job⟩ := s
  cases job <;> simp [retire, Option.filter]
  split <;> simp_all

def query (m : Option (Except ErrorCode Log.Completion)) (s : Slot)
    (value : Option Log.Completion) (sample : Poll → Log.Watch)
    (file : Log.File) (after : Nat) (maxBytes timeoutMs : Option Nat) : Except ErrorCode Log.Progress :=
  let observed := (observe s timeoutMs value).map sample
  Log.follow m observed file after maxBytes timeoutMs

theorem savedUsesDisk (m : Option (Except ErrorCode Log.Completion))
    (screen : Option Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) (saved : c.unsaved = false)
    (value : Option Log.Completion) (sample : Poll → Log.Watch)
    (file : Log.File) (after : Nat) (maxBytes timeoutMs : Option Nat) :
    query m (retire ⟨screen, some job⟩).2 value sample file after maxBytes timeoutMs =
      Log.follow m none file after maxBytes timeoutMs := by
  rw [retires screen job c done saved]
  rfl

theorem unsavedAfterRetire (screen : Option Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) (failed : c.unsaved = true)
    (file : Log.File) (after : Nat) (maxBytes timeoutMs : Option Nat) :
    query (some (.error .noSuchSession)) (retire ⟨screen, some job⟩).2
      (some c) (fun poll => ⟨true, poll.initial⟩) file after maxBytes timeoutMs =
      Log.follow (some (.error .noSuchSession)) (some ⟨true, some c⟩) file after maxBytes timeoutMs := by
  rw [survives screen job c done failed]
  simp [query, observe, channel, done]

inductive EndPlan where
  | pending (batch : Nat)
  | exited (id : String) (status : Exit)
  | erase (id : String)
  | defer (id : String)
  | save (screen : Nat)
  deriving DecidableEq, Repr

def endPlan (screen batch : Nat) (id : String) (policy : OnExit) (stopping : Bool)
    (status : Exit) : List EndPlan :=
  let events := [EndPlan.pending batch, .exited id status]
  if stopping then events else
    match policy with
    | .keep => events ++ [.save screen]
    | .remove => events ++ [.erase id, .defer id]

inductive RemovePlan where
  | mark (screen : Nat) (removed : Bool)
  | close (screen : Nat) (removed : Bool)
  | wake (screen : Nat)
  | erase (id : String)
  | removed (id : String)
  deriving DecidableEq, Repr

def removePlan (id : String) (slot : Slot) : Slot × List RemovePlan :=
  let (screen, next) := retire slot
  (next, match screen with
    | none => []
    | some h => [.mark h true, .close h true, .wake h, .erase id, .removed id])

theorem repeated (id : String) (s : Slot) :
    removePlan id (removePlan id s).1 = ((removePlan id s).1, []) := by
  simp [removePlan, once]

theorem keepsResult (id : String) (h : Nat) (job : Job) (c : Log.Completion)
    (done : job.result = some c) (failed : c.unsaved) :
    let (next, requests) := removePlan id ⟨some h, some job⟩
    get next = .error .noSuchSession ∧ channel next = some (job.watch, some c) ∧
      requests = [.mark h true, .close h true, .wake h, .erase id, .removed id] := by
  simp [removePlan, survives (some h) job c done failed, get, channel, done]

end V2.Lifecycle

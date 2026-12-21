import V2.SaveFile
import V2.Persist

namespace V2.SaveCut

inductive Request where
  | due
  | force
  | shutdown

inductive Gate where
  | skip
  | erase
  | enter

def permit (stopping : Bool) (s : State) : Request → Gate
  | .shutdown => match Shutdown.finalSave s.terminal with
    | .remove => .erase
    | .parkLocked => .enter
  | .force => if Parking.admit stopping false s.schedule then .enter else .skip
  | .due => if Parking.admit stopping true s.schedule then .enter else .skip

def start (s : State) (now : Nat) : Parking.Action × State :=
  let (action, schedule) := Parking.beginSave s.managed (!s.terminal.resident) s.schedule now
  (action, {s with schedule})

structure Turn where
  request : Request
  stopping : Bool
  gate : State
  held : State
  same : gate.key = held.key

def beginTurn (t : Turn) (now : Nat) : Parking.Action × State :=
  match permit t.stopping t.gate t.request with
  | .skip => (.skip, t.held)
  | .erase => (.delete, t.held)
  | .enter => start t.held now

def Turn.stale (t : Turn) (lookup : String → Option Nat) : Bool :=
  match t.request with
  | .shutdown => false
  | _ => Shutdown.stale t.gate.terminal.removed t.gate.key.handle (lookup t.gate.key.id)

def postLookup (t : Turn) (now : Nat) (lookup : String → Option Nat) : Parking.Action × State :=
  if t.stale lookup then (.skip, t.held) else beginTurn t now

theorem forcedSave (t : Turn) (force : t.request = .force) (now : Nat)
    (lookup : String → Option Nat) :
    postLookup t now lookup =
      if t.stopping || t.stale lookup then (.skip, t.held) else start t.held now := by
  cases h : t.stopping <;> simp [postLookup, beginTurn, permit, force, h, Parking.admit,
    Shutdown.routineSave]

theorem graceAndRetirement :
    let s : State := ⟨⟨"s", 88⟩, Lifecycle.standalone 88, ⟨true, some "done", .keep, true⟩,
      false, 1, 0, Parking.clean, "", ⟨0, []⟩, 0⟩
    let t : Turn := ⟨.force, false, s, s, rfl⟩
    (postLookup t 7 (fun id => if id = "s" then some 88 else none)).1 = .pair ∧
    postLookup t 7 (fun _ => none) = (.skip, s) ∧
    postLookup t 7 (fun _ => some 89) = (.skip, s) ∧
    postLookup { t with request := .shutdown } 7 (fun _ => some 88) = (.delete, s) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem heldAfterRetirement (t : Turn) (now : Nat) (occupant : Lifecycle.Slot) :
    let other := {t with held := {t.held with slot := occupant}}
    (beginTurn other now).1 = (beginTurn t now).1 ∧
    (beginTurn other now).2.slot = occupant := by
  unfold beginTurn
  cases h : permit t.stopping t.gate t.request <;> simp [start, h]

theorem editsAtStop (s : State) (keep : s.terminal.gone = false) (standalone : s.managed = false)
    (label : String) (records : Program.Table) (tick now : Nat) :
    let next := (update s label records true tick).1
    let turn : Turn := ⟨.shutdown, true, next, next, rfl⟩
    permit true next .due = .skip ∧ permit true next .force = .skip ∧
    (beginTurn turn now).1 = (if s.terminal.resident then .pair else .metadata) ∧
    (beginTurn turn now).2.label = label ∧ (beginTurn turn now).2.records = records ∧
    (beginTurn turn now).2.schedule.pending = none := by
  cases resident : s.terminal.resident <;>
    simp [beginTurn, permit, Shutdown.finalSave, Parking.admit, Shutdown.routineSave, start,
      update, keep, standalone, Parking.touch, Parking.beginSave, resident]

structure Pair where
  key : Key
  revision : Nat
  ordinal : Nat
  generation : Nat
  file : File
  bytes : List UInt8

def capture (s : State) (millis : Int) (engine stamp : String) (view : Session)
    (commands : List Command) (bytes : List UInt8) : Pair :=
  ⟨s.key, s.revision, s.ordinal, Parking.generation millis s.lastGeneration,
    archive engine stamp {view with id := s.key.id, label := s.label} s.records commands, bytes⟩

def decision (s : State) (outcome : Persist.Outcome) : Parking.Completion Unit :=
  if s.terminal.gone then .remove else if outcome.ok then .saved else .warn ()

def cleanup (root : Persist.Path) (key : Key) (observed : Lifecycle.Terminal) (report : Persist.Report) :
    Persist.World :=
  if observed.gone then report.world.issue (.removeTree (root ++ [key.id])) else report.world

theorem staleAfterEdit (s : State) (label : String) (records : Program.Table) (tick : Nat)
    (keep : s.terminal.gone = false) (ms : Int) (stamp engine : String) (view : Session)
    (cs : List Command) (bytes : List UInt8) :
    let old := capture s ms engine stamp view cs bytes
    let next := (update s label records true tick).1
    old.revision = next.revision ∧ old.ordinal < next.ordinal ∧
    next.schedule.pending.isSome = true := by
  simp [update, capture, Parking.touch, keep]

theorem recheck (t : State) (root : Persist.Path) (packet : Pair)
    (same : packet.key = t.key) (gone : t.terminal.gone = true) (report : Persist.Report) :
    decision t report.outcome = .remove ∧
    (cleanup root packet.key t.terminal report).trace =
      report.world.trace ++ [(.removeTree (root ++ [t.key.id]), report.world.answer)] := by
  simp [decision, cleanup, gone, same, Persist.World.issue]

def rewriteResult (later : State) (tick : Nat) (outcome : Persist.Outcome) : State :=
  {later with schedule := Parking.rewritten outcome.ok later.schedule tick}

theorem afterRewrite (later : State) (tick : Nat) (outcome : Persist.Outcome) :
    let ret := rewriteResult later tick outcome
    ret.revision = later.revision ∧ ret.lastGeneration = later.lastGeneration ∧
    ret.ordinal = later.ordinal ∧ ret.records = later.records ∧ ret.label = later.label ∧
    (ret.schedule.pending.isSome = true ↔ later.schedule.pending.isSome ∨ outcome ≠ .saved) := by
  cases outcome <;> simp [rewriteResult, Parking.rewritten, Parking.touch, Persist.Outcome.ok]

end V2.SaveCut

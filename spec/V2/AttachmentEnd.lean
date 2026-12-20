import V2.Printable
import V2.Errors
import V2.Lifecycle

namespace V2.AttachmentEnd

inductive Reason where
  | closed | removed | stopping | detached
  deriving DecidableEq, Repr

def Reason.name : Reason → String
  | .closed => "closed"
  | .removed => "removed"
  | .stopping => "stopping"
  | .detached => "detached"

inductive Notice where
  | closed (reason : Reason) (message : Option String)
  | error (code : ErrorCode) (message : String)
  deriving DecidableEq, Repr

def Notice.ends : Notice → Bool
  | .closed .. => true
  | .error code _ => !code.keepsAttachment

abbrev Winner := Option Notice

def clientClose := Notice.closed .closed none

def surplus : Notice → Bool
  | .closed .. => false
  | .error .. => true

def endingFrames (winner : Winner) (queued : List Notice) : List Notice :=
  winner.toList ++ queued.filter surplus

inductive Lifetime where
  | active
  | ending (winner : Winner)
  | finished (winner : Winner)
  deriving DecidableEq, Repr

def receive (state : Lifetime) (next : Winner) : Lifetime :=
  match state with
  | .active => if next.all Notice.ends then .ending next else .active
  | other => other

def finish (state : Lifetime) (queue : List Notice) : Lifetime × List Notice :=
  match state with
  | .ending first => (.finished first, endingFrames first queue)
  | _ => (state, [])

theorem oneWinner (first : Winner) (ends : first.all Notice.ends = true)
    (later : List Winner) (queue after : List Notice) :
    let before := later.foldl receive (receive .active first)
    finish before queue = (.finished first, endingFrames first queue) ∧
      finish (finish before queue).1 after = (.finished first, []) := by
  have stable : later.foldl receive (.ending first) = .ending first := by
    induction later with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp [receive, ends, stable, finish]

theorem closeFirst (pending : List Notice) :
    endingFrames (some clientClose) pending = clientClose :: pending.filter surplus ∧
      (endingFrames (some clientClose) pending).filter (!surplus ·) = [clientClose] := by
  simp [endingFrames, clientClose, surplus, List.filter_filter]

theorem terminal (n : Notice) :
    (receive .active (some n) = .active ↔ n.ends = false) ∧
    (n.ends = false ↔ ∃ e msg, n = .error e msg ∧
      (e = .readOnly ∨ e = .notRunning ∨ e = .inputOverflow)) := by
  cases n <;> simp [receive, Notice.ends, ErrorCode.keeps_iff]

theorem controlExample : printable "a\n\x7f\u0080\u009f\u00a0λ" = "a????\u00a0λ" := by decide

structure Viewer where
  id : Nat
  finished : Bool
  sender : Option Nat
  deriving DecidableEq, Repr

abbrev Route := Nat × Nat

def Viewer.route (v : Viewer) : Option Route := v.sender.map (v.id, ·)

def detach (limit : Nat) (audience : Option (List Viewer)) (id : Nat) (why : Option String) :
    Except ErrorCode (Option (Route × Notice)) := do
  if why.any (·.utf8ByteSize > limit) then throw .limitExceeded
  let some viewers := audience | throw .noSuchSession
  let some v := viewers.find? (·.id == id) | throw .noSuchAttachment
  return v.route.map fun route => (route, .closed .detached (why.map printable))

theorem detachFound (limit id : Nat) (vs : List Viewer) (why : Option String)
    (fits : why.any (·.utf8ByteSize > limit) = false) (v : Viewer)
    (found : vs.find? (·.id == id) = some v) (sender : Nat) (live : v.sender = some sender) :
    detach limit (some vs) id why = .ok (some ((v.id, sender), .closed .detached (why.map printable))) := by
  simp [detach, fits, found, Viewer.route, live]
  rfl

def removeGuard (stopping : Bool) (status : Option Status) : Option ErrorCode :=
  if stopping then some .internal else
    match status with
    | none => some .noSuchSession
    | some .running => some .running
    | some .exited | some .restored => none

def explicit (vs : List Viewer) : Bool := vs.all (·.finished)

def targets (finishedOnly : Bool) (vs : List Viewer) : List Route :=
  (vs.filter fun v => !finishedOnly || v.finished).filterMap Viewer.route

theorem selected (onlyFinished : Bool) (vs : List Viewer) (id sender : Nat) :
    (id, sender) ∈ targets onlyFinished vs ↔
      ∃ v ∈ vs, v.id = id ∧ v.sender = some sender ∧ (onlyFinished → v.finished) := by
  cases onlyFinished <;> simp [targets, Viewer.route, and_comm, and_left_comm, and_assoc]

inductive Plan where
  | retire
  | defer (deadline : Nat) (deletePark : Bool)
  | keep
  deriving DecidableEq, Repr

def onExit (now grace : Nat) (events : List Lifecycle.EndPlan) : Plan :=
  match events.getLast? with
  | some (.defer id) => .defer (now + grace) (events.contains (.erase id))
  | _ => .keep

def request (now grace : Nat) (vs : List Viewer) : Plan :=
  if explicit vs then .retire else .defer (now + grace) false

def graceNs (millis : Nat) := 1000000 * millis

theorem immediate (now grace : Nat) (vs : List Viewer) :
    request now grace vs = .retire ↔ ∀ v ∈ vs, v.finished = true := by
  rw [← List.all_eq_true]
  change request now grace vs = .retire ↔ explicit vs
  unfold request
  cases explicit vs <;> simp

def due (stopping : Bool) (now : Nat) : Plan → Bool
  | .keep => false
  | .retire => true
  | .defer deadline _ => !stopping && decide (deadline ≤ now)

structure Listing where
  slot : Lifecycle.Slot
  park : Bool
  log : Bool
  record : Bool
  deriving DecidableEq, Repr

def audience (members : Nat → List Viewer) : Lifecycle.RemovePlan → List Route
  | .close handle true => targets false (members handle)
  | _ => []

def retire (id : String) (state : Listing) (members : Nat → List Viewer) : Listing × List Route :=
  let (next, effects) := Lifecycle.removePlan id state.slot
  ({state with slot := next, park := state.park && !effects.contains (.erase id)},
    effects.flatMap (audience members))

def beginPlan (id : String) (state : Listing) (members : Nat → List Viewer)
    (sweep : List Viewer) : Plan → Listing × List Route
  | .keep => (state, [])
  | .retire => retire id state members
  | .defer _ true => ({state with park := false}, [])
  | .defer _ false => (state, targets true sweep)

def tick (id : String) (state : Listing) (members : Nat → List Viewer) (stopping : Bool)
    (now : Nat) (plan : Plan) :=
  if due stopping now plan then retire id state members else (state, [])

theorem explicitGrace (id : String) (members : Nat → List Viewer) (state : Listing)
    (now grace : Nat) (check sweep : List Viewer) (v : Viewer) (present : v ∈ check) (pending : v.finished = false) :
    request now grace check = .defer (now + grace) false ∧
    beginPlan id state members sweep (request now grace check) = (state, targets true sweep) := by
  have h : explicit check = false := by
    cases e : explicit check with
    | false => rfl
    | true => exact Bool.noConfusion (pending.symm.trans (List.all_eq_true.mp e v present))
  simp [request, h, beginPlan]

theorem automaticGrace (id : String) (state : Listing) (members : Nat → List Viewer)
    (vs : List Viewer) (screen batch now grace : Nat) (e : Exit) :
    let actions := Lifecycle.endPlan screen batch id .remove false e
    onExit now grace actions = .defer (now + grace) true ∧
      beginPlan id state members vs (onExit now grace actions) = ({state with park := false}, []) := by
  simp [Lifecycle.endPlan, onExit, beginPlan]

theorem grace (id : String) (state : Listing) (members : Nat → List Viewer)
    (deadline now : Nat) (auto stopping : Bool) (handle : Nat)
    (found : state.slot.screen = some handle) :
    tick id state members stopping now (.defer deadline auto) =
      if stopping ∨ now < deadline then (state, [])
      else ({state with slot := (Lifecycle.retire state.slot).2, park := false},
        targets false (members handle)) := by
  cases stopping <;> simp [tick, due, retire, Lifecycle.removePlan, Lifecycle.retire,
    found, audience, ← Nat.not_le, ite_not]

theorem alreadyRemoved (id : String) (state : Listing) (members later : Nat → List Viewer) :
    let next := (retire id state members).1
    retire id next later = (next, []) := by
  simp [retire, Lifecycle.repeated]

theorem rejoin :
    let first := [Viewer.mk 5 true (some 83), ⟨8, false, some 14⟩]
    let pending := request 4 10 first
    let state := Listing.mk (Lifecycle.standalone 1) true true true
    beginPlan "s" state (fun _ => first) first pending = (state, [(5, 83)]) ∧
    tick "s" state (fun _ => [⟨8, true, some 14⟩]) false 13 pending = (state, []) ∧
    tick "s" state (fun _ => [⟨8, true, some 14⟩, ⟨11, false, some 81⟩]) false 14 pending =
      (⟨Lifecycle.vacant, false, true, true⟩, [(8, 14), (11, 81)]) := by decide

end V2.AttachmentEnd

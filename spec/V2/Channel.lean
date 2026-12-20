import V2.Connection
import V2.Size

namespace V2.Channel

open Access

abbrev Seen := Connection.Channel

def openNow (slot : Seen) := (Connection.live slot).isSome

inductive Effect where
  | drop
  | endAttempt (channel : BitVec 32) (code : ErrorCode)
  | error (channel : BitVec 32) (code : ErrorCode)
  | queue (id : Nat) (session : String) (bytes : List UInt8)
  | report (id : Nat) (session : String) (r : Size.Report)

def input (ch : BitVec 32) (atWrite : Seen) (bytes : List UInt8) : Effect :=
  match channelWrite atWrite with
  | .missing => .drop
  | .readOnly => .error ch .readOnly
  | .writable id session => .queue id session bytes

def viewport (ch : BitVec 32) (initial atWrite : Seen) (decoded : Option Size.Report)
    (running : Bool) : Effect :=
  if openNow initial then
    match decoded with
    | none => .endAttempt ch .invalidRequest
    | some r =>
      if Size.valid r.dimensions then
        match channelWrite atWrite with
        | .missing => .drop
        | .readOnly => .error ch .readOnly
        | .writable id session =>
          if running then .report id session r else .error ch .notRunning
      else .endAttempt ch .invalidRequest
  else .drop

theorem absent (ch : BitVec 32) (initial atWrite : Seen) (decoded : Option Size.Report)
    (running : Bool) (missing : openNow initial = false) :
    viewport ch initial atWrite decoded running = .drop := by simp [viewport, missing]

theorem failedBeforePermission (ch : BitVec 32) (initial atWrite : Seen) (running : Bool)
    (live : openNow initial = true) :
    viewport ch initial atWrite none running = .endAttempt ch .invalidRequest := by
  simp [viewport, live]

theorem lostBeforeWrite (ch : BitVec 32) (initial atWrite : Seen) (r : Size.Report)
    (running : Bool) (valid : Size.valid r.dimensions) (lost : channelWrite atWrite = .missing) :
    viewport ch initial atWrite (some r) running = .drop := by
  simp [viewport, valid, lost]

theorem reportsOnlyWhenLive (ch : BitVec 32) (initial atWrite : Seen) (decoded : Option Size.Report)
    (running : Bool) (id : Nat) (session : String) (r : Size.Report) :
    viewport ch initial atWrite decoded running = .report id session r ↔
      openNow initial = true ∧ decoded = some r ∧ Size.valid r.dimensions ∧
      channelWrite atWrite = .writable id session ∧ running = true := by
  unfold viewport
  cases decoded <;> cases channelWrite atWrite <;> cases openNow initial <;> cases running <;>
    simp [and_assoc, and_comm, and_left_comm]
  all_goals split <;> simp_all
  all_goals intro _ _ equal; subst r; assumption

def direct (recheck : Seen) (sent : Bool) := !(openNow recheck && sent)

theorem endRace (recheck : Seen) (sent : Bool) :
    direct recheck sent = true ↔ openNow recheck = false ∨ sent = false := by
  unfold direct
  cases openNow recheck <;> cases sent <;> decide

structure Entry where
  id : Nat
  lastInput : Option String

def mark (ok : Bool) (timestamp : String) (row : Option Entry) :=
  if ok then row.map fun r => {r with lastInput := some timestamp} else row

def markFirst (ok : Bool) (timestamp : String) (id : Nat) : List Entry → List Entry
  | [] => []
  | row :: more =>
    if row.id = id then (if ok then {row with lastInput := some timestamp} else row) :: more
    else row :: markFirst ok timestamp id more

theorem refused (timestamp : String) (id : Nat) (rows : List Entry) :
    markFirst false timestamp id rows = rows := by
  induction rows <;> simp_all [markFirst]

theorem first (timestamp : String) (id : Nat) (rows : List Entry) (ok : Bool) :
    (markFirst ok timestamp id rows).find? (·.id == id) =
      mark ok timestamp (rows.find? (·.id == id)) := by
  induction rows with
  | nil => cases ok <;> rfl
  | cons row more ih =>
    by_cases hit : row.id = id
    · cases ok <;> simp [markFirst, hit, mark]
    · simp [markFirst, hit, ih]

end V2.Channel

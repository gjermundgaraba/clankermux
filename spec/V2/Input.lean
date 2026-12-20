import V2.Errors

namespace V2.Input

structure UnitData where
  bytes : List UInt8
  done : Option Nat
  deriving DecidableEq

def overflow := "input queue full"

def notRunning (active : Bool) :=
  if active then "the PTY has closed" else "session is not running"

def reserve (free : Option Nat) (size : Nat) : Bool :=
  decide (size ≤ 2^32 - 1) && free.any fun n => decide (size ≤ n)

def push (free : Option Nat) (accept : UnitData → Nat → Bool)
    (unit : UnitData) : Except ErrorCode Unit :=
  if !reserve free unit.bytes.length then .error .inputOverflow
  else if accept unit unit.bytes.length then .ok ()
  else .error .notRunning

inductive Endpoint where
  | inactive
  | noPty
  | queue (free : Option Nat)

def attempt (to : Endpoint) (accept : UnitData → Nat → Bool) (unit : UnitData) : Except ErrorCode Unit :=
  match to with
  | .inactive | .noPty => .error .notRunning
  | .queue free => push free accept unit

def charge (units : List UnitData) : Nat := (units.map (·.bytes.length)).sum

theorem bounded (units : List UnitData) (capacity : Nat) (fits : charge units ≤ capacity)
    (unit : UnitData) (accept : UnitData → Nat → Bool)
    (accepted : push (some (capacity - charge units)) accept unit = .ok ()) :
    charge (units ++ [unit]) ≤ capacity := by
  simp [push, reserve] at accepted
  simp [charge] at *
  grind

structure Seen where
  offset : Option Nat
  touched : Bool
  deriving DecidableEq

def note (unit : UnitData) (offset : Nat) (state : Seen) : Seen :=
  ⟨if unit.bytes.isEmpty then state.offset else some offset, true⟩

def enqueue (to : Endpoint) (offset : Nat) (state : Seen) (unit : UnitData)
    (accept : UnitData → Nat → Bool) : Except ErrorCode Unit × Seen :=
  let result := attempt to accept unit
  (result, match result with
    | .ok () => note unit offset state
    | .error _ => state)

def rejection (free : Nat) (size : Nat) : ErrorCode :=
  if size > free ∨ size ≥ 2^32 then .inputOverflow else .notRunning

theorem receiverGone (free : Nat) (unit : UnitData) (off : Nat) (before : Seen) :
    enqueue (.queue (some free)) off before unit (fun _ _ => false) =
      (.error (rejection free unit.bytes.length), before) := by
  simp [enqueue, attempt, push, rejection, reserve]
  grind

theorem overlap (free : Nat) (unit : UnitData) (off : Nat) (before : Seen)
    (excess : free < unit.bytes.length) :
    enqueue (.queue (some free)) off before unit (fun _ _ => false) =
        (.error .inputOverflow, before) ∧
    enqueue .noPty off before unit (fun _ _ => false) = (.error .notRunning, before) ∧
    enqueue .inactive off before unit (fun _ _ => false) = (.error .notRunning, before) := by
  rw [receiverGone]
  exact ⟨by simp [rejection, excess], rfl, rfl⟩

end V2.Input

import V2.SnapshotTransfer

namespace V2.Client.Screen

inductive Packet where
  | snapshot (payload : List UInt8)
  | signal

inductive Step where
  | wait | reject | pass | decode | history
  deriving DecidableEq

def requested (visible : Bool) : Packet → Step
  | .snapshot _ => if visible then .history else .wait
  | .signal => if visible then .pass else .decode

def observed (data : List UInt8) (visible : Bool) : Packet → Step
  | .snapshot payload =>
    if visible then .history
    else if (SnapshotTransfer.readyEnd (data ++ payload)).isSome then .decode else .wait
  | .signal => if visible then .pass else .reject

def display (step : Step) (succeeded : Bool) := decide (step = .decode) && succeeded

theorem early (data payload : List UInt8) (last : Nat)
    (ready : SnapshotTransfer.readyEnd (data ++ payload) = some last) :
    display (observed data false (.snapshot payload)) true = true ∧
    display (requested false (.snapshot payload)) true = false ∧
    display (observed (data ++ payload) true .signal) true = false ∧
    display (requested false .signal) true = true := by
  simp [display,observed,requested,ready]

theorem signal (data : List UInt8) (visible : Bool) :
    observed data visible .signal = (if visible then .pass else .reject) := rfl

theorem split :
    let bytes : List UInt8 := List.replicate 10 0 ++ [5] ++ List.replicate 8 0
    observed [] false (.snapshot bytes) = .wait ∧
    observed bytes false (.snapshot [0]) = .decode ∧
    requested false (.snapshot [0]) = .wait := by
  decide +kernel

end V2.Client.Screen

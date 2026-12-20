import V2.Lifecycle
import V2.Program
import V2.Parking

namespace V2.SaveCut

structure Key where
  id : String
  handle : Nat
  deriving DecidableEq, Repr

structure State where
  key : Key
  slot : Lifecycle.Slot
  terminal : Lifecycle.Terminal
  managed : Bool
  revision : Nat
  lastGeneration : Nat
  schedule : Parking.Schedule
  label : String
  records : Program.Table
  ordinal : Nat

def visible (s : State) : Prop := s.slot.screen = some s.key.handle

def update (s : State) (label : String) (records : Program.Table) (changed : Bool) (now : Nat) :
    State × Bool :=
  let dirty := changed && !s.terminal.gone
  let updated := { s with
    label := if changed then label else s.label
    records := if changed then records else s.records
    ordinal := s.ordinal + changed.toNat
    schedule := if dirty then Parking.touch s.schedule now else s.schedule}
  (updated, dirty && !s.terminal.running)

end V2.SaveCut

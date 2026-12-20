import V2.SessionState

namespace V2.Read

structure Reply where
  text : String
  cols : Nat
  rows : Nat
  cursor : Option (Nat × Nat)
  offset : Nat
  status : Status
  truncated : Bool
  deriving DecidableEq, Repr

end V2.Read

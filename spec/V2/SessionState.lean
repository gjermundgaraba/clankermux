namespace V2

inductive OnExit where
  | remove
  | keep
  deriving DecidableEq, Repr

inductive Status where
  | running
  | exited
  | restored
  deriving DecidableEq, Repr

def Status.ofObservation (resident : Bool) (exitedAt : Option String) : Status :=
  if exitedAt.isSome then .exited else if resident then .running else .restored

end V2

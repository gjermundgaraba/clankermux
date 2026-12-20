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

end V2

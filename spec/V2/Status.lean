namespace V2

inductive ProgramState where
  | idle | working | done | blocked | error
  deriving DecidableEq, Repr

structure StatusRecord where
  id : String
  state : ProgramState
  kind : Option String := none
  app : Option String := none
  title : Option String := none
  msg : Option String := none
  progress : Option Nat := none
  updatedAt : String
  seen : Option Bool := none
  deriving DecidableEq, Repr

structure Attention where
  state : ProgramState
  kind : Option String := none
  app : Option String := none
  msg : Option String := none
  record : String
  deriving DecidableEq, Repr

end V2

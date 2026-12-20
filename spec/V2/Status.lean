namespace V2

inductive ProgramState where
  | idle | working | done | blocked | error
  deriving DecidableEq, Repr

def ProgramState.all : List ProgramState := [.idle, .working, .done, .blocked, .error]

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

structure Reported where
  record : StatusRecord
  tick : Nat
  deriving DecidableEq, Repr

structure Attention where
  state : ProgramState
  kind : Option String := none
  app : Option String := none
  msg : Option String := none
  record : String
  deriving DecidableEq, Repr

inductive StatusReason where
  | report | clear | prompt | exit | restore | evicted | ack
  deriving DecidableEq, Repr

def StatusReason.name : StatusReason → String
  | .report => "report"
  | .clear => "clear"
  | .prompt => "prompt"
  | .exit => "exit"
  | .restore => "restore"
  | .evicted => "evicted"
  | .ack => "ack"

inductive StatusChange where
  | changed (record : StatusRecord) (reason : StatusReason)
  | removed (ids : List String) (reason : StatusReason)
  deriving DecidableEq, Repr

end V2

import V2.Status
import V2.Connection
import V2.Size
import V2.Command
import V2.SessionState
import V2.Stream

namespace V2

structure SizeInfo where
  policy : Size.Policy
  owner : Option Nat
  deriving DecidableEq, Repr

structure AttachmentInfo where
  channel : Nat
  client : Connection.Peer
  readOnly : Bool
  viewport : Option Size.Dimensions
  since : String
  lastInput : Option String
  deriving DecidableEq, Repr

structure Session where
  id : String
  label : String
  status : Status
  argv : List String
  cwd : String
  pid : Option Nat
  cols : Nat
  rows : Nat
  title : String
  pwd : String
  onExit : OnExit
  createdAt : String
  exitedAt : Option String
  exit : Option Exit
  cursor : Cursor
  attachments : List AttachmentInfo
  command : Option Command
  programStatus : Option (List StatusRecord)
  attention : Option Attention
  size : SizeInfo
  deriving DecidableEq, Repr

def Session.view (s : Session) (inspect : Bool) : Session :=
  if inspect then s else { s with programStatus := none }

end V2

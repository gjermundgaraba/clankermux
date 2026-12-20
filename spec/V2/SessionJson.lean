import V2.PagesSession
import V2.ControlJson

namespace V2.Payload

def optionalField {α : Type} (name : String) (encode : α → Json) (value : Option α) :
    List (String × Json) :=
  value.toList.map (fun x => (name, encode x))

def programName : ProgramState → String
  | .idle => "idle"
  | .working => "working"
  | .done => "done"
  | .blocked => "blocked"
  | .error => "error"

def recordObject (r : StatusRecord) : Json :=
  .obj ([("id", .str r.id), ("state", .str (programName r.state))] ++
    optionalField "kind" .str r.kind ++ optionalField "app" .str r.app ++
    optionalField "title" .str r.title ++ optionalField "msg" .str r.msg ++
    optionalField "progress" (fun n : Nat => .int n) r.progress ++
    [("updated_at", .str r.updatedAt)] ++ optionalField "seen" .bool r.seen)

def attentionObject (a : Attention) : Json :=
  .obj ([("state", .str (programName a.state))] ++
    optionalField "kind" .str a.kind ++ optionalField "app" .str a.app ++
    optionalField "msg" .str a.msg ++ [("record", .str a.record)])

def commandObject (c : Command) : Json :=
  .obj ([("start", .int c.start)] ++ optionalField "output" (fun n : Nat => .int n) c.output ++
    optionalField "end" (fun n : Nat => .int n) c.end ++ optionalField "exit" .int c.exit)

def exitObject : Exit → Json
  | .code n => .obj [("code", .int n)]
  | .signal name => .obj [("signal", .str name)]

def cellsObject (d : Size.Dimensions) : Json :=
  .obj [("cols", .int d.cols), ("rows", .int d.rows)]

def attachmentObject (a : AttachmentInfo) : Json :=
  .obj ([("channel", .int a.channel), ("client", peerObject a.client), ("read_only", .bool a.readOnly)] ++
    optionalField "viewport" cellsObject a.viewport ++ [("since", .str a.since)] ++
    optionalField "last_input" .str a.lastInput)

def policyName : Size.Policy → String
  | .latest => "latest"
  | .smallest => "smallest"
  | .fixed => "fixed"

def sizeObject (s : SizeInfo) : Json :=
  .obj ([("policy", .str (policyName s.policy))] ++ optionalField "owner" (fun n : Nat => .int n) s.owner)

def statusName : Status → String
  | .running => "running"
  | .exited => "exited"
  | .restored => "restored"

def onExitName : OnExit → String
  | .keep => "keep"
  | .remove => "remove"

def sessionObject (s : Session) : Json :=
  .obj ([("id", .str s.id), ("label", .str s.label), ("status", .str (statusName s.status)),
    ("argv", .arr (s.argv.map .str)), ("cwd", .str s.cwd)] ++
    optionalField "pid" (fun n : Nat => .int n) s.pid ++
    [("cols", .int s.cols), ("rows", .int s.rows), ("title", .str s.title), ("pwd", .str s.pwd),
    ("on_exit", .str (onExitName s.onExit)), ("created_at", .str s.createdAt)] ++
    optionalField "exited_at" .str s.exitedAt ++ optionalField "exit" exitObject s.exit ++
    [("offset", .int s.cursor.offset), ("marker", .int s.cursor.marker),
    ("attachments", .arr (s.attachments.map attachmentObject))] ++
    optionalField "command" commandObject s.command ++
    optionalField "program_status" (fun records => .arr (records.map recordObject)) s.programStatus ++
    optionalField "attention" attentionObject s.attention ++ [("size", sizeObject s.size)])

end V2.Payload

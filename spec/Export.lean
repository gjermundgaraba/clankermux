import V2.Wire
import V2.Access
import V2.Finality
import Lean.Data.Json

open Lean V2

def phases : List Phase := [.streaming, .exited]
def frames : List StreamFrame := [.output, .resized, .exited]

example (p : Phase) : p ∈ phases := by cases p <;> decide
example (f : StreamFrame) : f ∈ frames := by cases f <;> decide

instance : ToJson Phase where
  toJson
    | .streaming => "streaming"
    | .exited => "exited"

instance : ToJson StreamFrame where
  toJson
    | .output => "output"
    | .resized => "resized"
    | .exited => "exited"

#guard (phases.map toJson).eraseDups.length == phases.length
#guard (frames.map toJson).eraseDups.length == frames.length

def transitions := phases.flatMap fun p => frames.map fun f =>
  Json.mkObj [("phase", toJson p), ("frame", toJson f), ("next", toJson (step p f))]

instance : ToJson Event where
  toJson e :=
    let fields : List (String × Json) := match e.observation with
      | .opened .fresh => [("kind", "open")]
      | .opened .bootstrap => [("kind", "open"), ("mode", "bootstrap")]
      | .opened .ended => [("kind", "open"), ("mode", "ended")]
      | .opened .resume => [("kind", "open"), ("mode", "resume")]
      | .output text => [("kind", toJson StreamFrame.output), ("text", text)]
      | .resized cols rows => [("kind", toJson StreamFrame.resized), ("cols", toJson cols), ("rows", toJson rows)]
      | .exited code => [("kind", toJson StreamFrame.exited), ("code", toJson code)]
      | .closed => [("kind", "closed")]
      | .snapshot => [("kind", "snapshot")]
      | .snapshotEnd => [("kind", "snapshot_end")]
      | .gap => [("kind", "gap")]
      | .rejected => [("kind", "rejected")]
      | .notRunning => [("kind", "not_running")]
      | .disconnect => [("kind", "disconnect")]
    Json.mkObj (("connection", toJson e.connection) :: ("channel", toJson e.channel) :: fields)

def trace (name : String) (batches : List (List Event)) (expected : Option Nat := none) :
    IO Json := do
  let actual := firstBad batches
  unless actual == expected do
    throw <| IO.userError s!"{name}: expected firstBad {expected}, got {actual}"
  return Json.mkObj [("name", name), ("batches", toJson batches), ("firstBad", toJson actual)]

def event (observation : Observation) (channel := 1) (connection := 1) : Event :=
  { observation, channel, connection }

def frameRow (k : FrameKind) : Json :=
  let direction := match k.direction with
    | .client => "client"
    | .server => "server"
  let channel := match k.channelKind with
    | .control => "0"
    | .attachment => "n"
    | .either => "0 or n"
  let payload := match k.payloadKind with
    | .json => "json"
    | .raw => "raw"
    | .empty => "empty"
  Json.mkObj [("name", k.name), ("type", toJson k.tag.toNat), ("direction", direction),
    ("channel", channel), ("payload", payload)]

instance : ToJson MethodClass where
  toJson
    | .read => "read"
    | .mutation => "mutation"
    | .stream => "stream"

instance : ToJson MethodAccess where
  toJson
    | .watch => "watch"
    | .interact => "interact"
    | .control => "control"

def access : Json :=
  let methods := Method.all.map fun m => Json.mkObj [
    ("name", m.name), ("class", toJson m.kind), ("access", toJson m.minAccess)]
  let keeps := ErrorCode.all.filter ErrorCode.keepsAttachment
  Json.mkObj [
    ("methods", toJson methods), ("errors", toJson (ErrorCode.all.map ErrorCode.name)),
    ("keepsAttachment", toJson (keeps.map ErrorCode.name))]

def headerRule : Json :=
  let parts := (headerParts ⟨.hello, 0, 0⟩).map fun (field, bytes) =>
    let (name, meaning) := match field with
      | .type => ("type", "Frame type, see below")
      | .flags => ("flags", "Reserved, send 0, ignore on receipt")
      | .channel => ("channel", "0 for control; an attachment otherwise")
      | .length => ("length", "Payload length, at most `limits.max_frame`")
    Json.mkObj [("name", name), ("size", toJson bytes.length), ("meaning", meaning)]
  Json.mkObj [("protocol", toJson protocolVersion), ("id", "header"),
    ("source", "spec/V2/Wire.lean"), ("length", toJson headerLen), ("parts", toJson parts)]

def limitRule : Json :=
  let limits := Limits.defaults
  let rows : List (String × Nat × Bool × String) := [
    ("max_frame", limits.maxFrame, true, "Payload bytes per frame"),
    ("control_body", limits.controlBody, true, "Client JSON payload bytes"),
    ("ring", limits.ring, true, "Retained stream bytes per session"),
    ("input_queue", limits.inputQueue, true, "Pending input bytes per session"),
    ("scrollback", limits.scrollback, true, "Scrollback per session"),
    ("continuation", limits.continuation, true, "Continuation tracking per session"),
    ("label", limits.label, true, "Label bytes"),
    ("text", limits.text, true, "Bytes per `cwd`, `title`, and `pwd`"),
    ("markers", limits.markers, false, "Retained markers per session"),
    ("records", limits.records, false, "Program status records per session"),
    ("commands", limits.commands, false, "Commands kept per session"),
    ("page", limits.page, false, "Sessions per `list` or `subscribe` reply"),
    ("hello_timeout", limits.helloTimeout, false, "Milliseconds allowed for `HELLO`"),
    ("remove_grace", limits.removeGrace, false, "Milliseconds before `on_exit: remove` removes"),
    ("events", limits.events, false, "Events retained for `subscribe {after}`"),
    ("attachments", limits.attachments, false, "Open attachments per session")]
  let fields := rows.map fun (name, value, bytes, meaning) =>
    Json.mkObj [("name", name), ("value", toJson value), ("bytes", toJson bytes), ("meaning", meaning)]
  Json.mkObj [("protocol", toJson protocolVersion), ("id", "default-limits"),
    ("source", "spec/V2/Limits.lean"), ("limits", toJson fields)]

def main (args : List String) : IO Unit := do
  let [out] := args | throw <| IO.userError "expected an output directory"
  let path := System.FilePath.mk out
  IO.FS.writeFile (path / "frames.json") ((toJson (FrameKind.all.map frameRow)).pretty 110 ++ "\n")
  IO.FS.writeFile (path / "access.json") (access.pretty 110 ++ "\n")
  IO.FS.writeFile (path / "header.json") (headerRule.pretty 110 ++ "\n")
  IO.FS.writeFile (path / "default-limits.json") (limitRule.pretty 110 ++ "\n")
  let start := event (.opened .fresh)
  let hello := event (.output "hello")
  let resize := event (.resized 20 5)
  let exit := event (.exited 7)
  let late := event (.output "world")
  let boot := event (.opened .bootstrap)
  let tail := [event .snapshot, event .snapshotEnd]
  let examples ← [
    trace "before-exit" [[start, hello]],
    trace "resize-and-exit" [[start, hello, resize], [late, exit]],
    trace "late-output" [[start, hello, exit], [late]] (some 3),
    trace "late-resize" [[start, exit], [resize]] (some 2),
    trace "duplicate-exit" [[start, exit], [exit]] (some 2),
    trace "snapshot-tail" [[boot, hello, exit], tail],
    trace "held-output" [[boot, exit], [late], tail] (some 2),
    trace "interleaved" [[start, event (.opened .fresh) 2, exit], [event (.output "hello") 2, late]] (some 4),
    trace "reuse" [[start, exit, event .closed], [start, hello]]
  ].mapM id
  let projection ← [
    trace "gap" [[start, exit, event .gap, late]] (some 3),
    trace "rejected-open" [[start, exit, event .closed, event .rejected, late]] (some 4),
    trace "nonterminal-error" [[start, exit, event .notRunning, late]] (some 3),
    trace "another-connection" [[start, exit, event (.opened .fresh) 1 2,
      event (.output "hello") 1 2, late]] (some 4),
    trace "after-snapshot" [[boot, exit], tail, [late]] (some 4)
  ].mapM id
  let first := [start, event .disconnect]
  let reconnect ← [
    trace "ended-snapshot" [first, [event (.opened .ended) 1 2]],
    trace "ended-resume" [first, [event (.opened .resume) 1 2,
      event (.output "hello") 1 2, event (.exited 7) 1 2]]
  ].mapM id
  let scope := "Track each attachment separately. Only a successful `OPEN` starts a new\n" ++
    "instance on that connection and channel. Neither a pending or rejected\n" ++
    "request nor another `ATTACHED` after a gap starts one. Read the server's\n" ++
    "stream frames in order across batches. Other frames, including snapshot\n" ++
    "data, `GAP` and errors, do not advance or reset this rule."
  let rule := Json.mkObj [
    ("protocol", toJson protocolVersion), ("id", "stream-finality"), ("source", "spec/V2/Finality.lean"),
    ("scope", scope),
    ("initial", toJson initial), ("transitions", toJson transitions),
    ("examples", toJson examples), ("projection", toJson projection), ("reconnect", toJson reconnect)]
  IO.FS.writeFile (path / "finality.json") (rule.pretty 110 ++ "\n")

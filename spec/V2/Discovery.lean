import V2.PageJson
import V2.ErrorJson
import V2.Access
import V2.Errors
import V2.Publication
import V2.Limits
import V2.Payload
import V2.SessionJson
import V2.Wire

namespace V2.Payload

private def req (name : String) (s : Shape) : Field Shape := ⟨name, .required, s⟩

private def opt (name : String) (s : Shape) : Field Shape := ⟨name, .nullAsAbsent, s⟩

private def strict (name : String) (s : Shape) : Field Shape := ⟨name, .optional, s⟩

private def client (name : String) (fs : List (Field Shape)) (rule : Option Rule := none) :=
  let body := Shape.record false fs
  Shape.named name (match rule with | some r => .where_ r body | none => body)

private def server (name : String) (fs : List (Field Shape)) :=
  Shape.named name (.record true fs)

private def choice (name : String) (values : List String) := Shape.named name (.choice values)

private def strings := Shape.array .text
private def u64 := Shape.uint 64
private def u32 := Shape.uint 32
private def u16 := Shape.uint 16
private def positive := Shape.where_ (.range 1 none) u16
private def idField := req "id" .text
private def sessionField := req "session" .text
private def channel := req "channel" u64
private def offset := req "offset" u64
private def seqField := req "seq" u64
private def cursorFields := [offset, req "marker" u64]
private def peerFields := [req "name" .text, req "version" .text]
private def peer := server "Peer" peerFields

def hello := client "Hello" [req "version" u32, req "client" (client "ClientPeer" peerFields),
  opt "engine" .text, strict "capabilities" strings]

def limits := server "Limits" (Limits.defaults.rows.map fun row => req row.1 u64)

def welcome := server "Welcome" [req "version" u32, req "server" peer, req "engine" .text,
  req "incarnation" .text, req "capabilities" strings, req "limits" limits]

private def requestId := req "id" (.sint 64)

def request := client "Request" [requestId, req "method" .text, req "params" .any]

def reply := server "Reply" [requestId, req "result" .any]

def errorCode := choice "ErrorCode" (ErrorCode.all.map ErrorCode.name)

def errorMessage := server "ErrorMessage" [opt "id" (.sint 64), req "code" errorCode,
  req "message" .text]

def resume := client "Resume" (req "incarnation" .text :: cursorFields)

def openParams := client "Open" [sessionField, strict "read_only" .boolean,
  strict "viewport" (client "Size" sizeFields), strict "profile" profile, strict "resume" resume]

def sizePolicy := choice "SizePolicy" ([.latest, .smallest, .fixed].map policyName)
def onExit := choice "OnExit" ([.remove, .keep].map onExitName)
def status := choice "Status" ([.running, .exited, .restored].map statusName)
def programState := choice "ProgramState" (ProgramState.all.map programName)

def exit := Shape.named "Exit" (.union "code" "signal" (.record true [req "code" (.sint 32)])
  (.record true [req "signal" .text]))

theorem exitVariant (v : Json) (h : exit.accepts .send v) :
    (v.member? "code").isSome ≠ (v.member? "signal").isSome := by
  rw [exit, Shape.accepts, Shape.accepts, Bool.and_eq_true] at h
  simpa using h.1

def statusRecord := server "StatusRecord" [idField, req "state" programState, opt "kind" .text,
  opt "app" .text, opt "title" .text, opt "msg" .text, opt "progress" (.uint 8),
  req "updated_at" .text, opt "seen" .boolean]

def attention := server "Attention" [req "state" programState, opt "kind" .text, opt "app" .text,
  opt "msg" .text, req "record" .text]

def command := server "Command" [req "start" u64, opt "output" u64, opt "end" u64,
  opt "exit" (.sint 32)]

private def clientInfo := [channel, req "client" peer, req "read_only" .boolean]

def attachmentInfo := server "AttachmentInfo" (clientInfo ++ [
  opt "viewport" (server "Cells" dimensions), req "since" .text, opt "last_input" .text])

def sizeInfo := server "SizeInfo" [req "policy" sizePolicy, opt "owner" u64]

def session := server "Session" ([idField, req "label" .text, req "status" status,
  req "argv" strings, req "cwd" .text, opt "pid" u32] ++ dimensions ++
  [req "title" .text, req "pwd" .text, req "on_exit" onExit, req "created_at" .text,
   opt "exited_at" .text, opt "exit" exit] ++ cursorFields ++
  [req "attachments" (.array attachmentInfo), opt "command" command,
   opt "program_status" (.array statusRecord), opt "attention" attention, ⟨"size", .receiverDefault, sizeInfo⟩])

def attached := server "Attached" (cursorFields ++ dimensions ++ [req "session" session,
  opt "snapshot_bytes" u64])

def exited := server "Exited" [seqField, offset, req "exit" exit]
def gap := server "Gap" [req "from" u64, req "to" u64]
def closedReason := choice "ClosedReason"
  ([.closed, .removed, .stopping, .detached].map AttachmentEnd.Reason.name)
def closedNotice := server "Closed" [req "reason" closedReason, opt "message" .text]

def runParams := client "RunParams" [req "argv" strings, opt "cwd" .text,
  opt "env" (.dict .text), strict "interactive" .boolean]

def started := server "Started" [sessionField, req "log" .text]

private def maxBytes := opt "max_bytes" (.where_ (.range 1 (some tailMaxBytes)) u64)

def followParams := client "FollowParams" [sessionField, req "after" u64,
  opt "timeout_ms" (.where_ (.range 0 (some 300000)) u64), maxBytes]

private def offsets := [req "start_offset" u64, req "next_offset" u64]

def progress := server "Progress" ([opt "exit" exit, req "data" .base64] ++ offsets ++
  [strict "incomplete" .boolean, strict "unsaved" .boolean])

def createParams := client "CreateParams" [opt "label" .text, opt "argv" strings, opt "cwd" .text,
  opt "env" (.dict .text), opt "cols" positive, opt "rows" positive, opt "on_exit" onExit,
  opt "size_policy" sizePolicy]

def page := server "Page" [req "sessions" (.array session), opt "next" .text]

def resizeParams := client "ResizeParams" [sessionField, opt "cols" positive, opt "rows" positive,
  opt "policy" sizePolicy] (some (.oneOrMore ["cols", "rows", "policy"]))

def readParams := client "ReadParams" [sessionField, opt "scrollback" u32,
  opt "format" (choice "ReadFormat" ["text", "vt", "html"]),
  opt "scope" (choice "ReadScope" ["screen", "history", "alternate", "last_command"])]

def read := server "Read" ([req "text" .text] ++ dimensions ++ [
  opt "cursor" (server "Cursor" [req "x" u16, req "y" u16]),
  offset, req "status" status, strict "truncated" .boolean])

def tailParams := client "TailParams" [sessionField, req "after" u64,
  opt "max_bytes" (.where_ (.range 1 none) u64)]

def tail := server "Tail" ([req "text" .text] ++ offsets ++ [
  req "complete" .boolean, strict "truncated" .boolean])

def recordParams := client "RecordParams" [sessionField, req "after" u64, maxBytes]
def recorded := server "Recorded" [req "exit" exit, offset, req "tail" tail]

def outputMatch := client "OutputMatch" [opt "text" (.where_ .positiveLength .text),
  opt "regex" .text] (some (.exactlyOne ["text", "regex"]))

def statusMatch := client "StatusMatch" [
  req "states" (.where_ .positiveLength (.array programState)), opt "record" .text]

def untilShape := client "Until" [opt "exited" (.where_ .trueOnly .boolean), strict "output" outputMatch,
  strict "status" statusMatch, opt "prompt" (.where_ .trueOnly .boolean), opt "quiet_ms" u64]
  (some (.oneOrMore ["exited", "output", "status", "prompt", "quiet_ms"]))

private def timeout := opt "timeout_ms" u64
private def sendWait := client "SendWait" [req "until" untilShape, timeout]

def sendParams := client "SendParams" [sessionField, opt "text" .text, opt "keys" strings,
  opt "data" .base64, strict "paste" .boolean, strict "wait" sendWait] (some .send)

def waitParams := client "WaitParams" [sessionField, req "until" untilShape,
  strict "after" (client "CursorParams" cursorFields), timeout]

private def atCursor := req "at" (server "StreamCursor" cursorFields)

def waited := server "Waited" [
  req "reason" (choice "WaitReason" ["exited", "matched", "status", "prompt", "quiet", "timeout"]),
  atCursor, opt "exit" exit, opt "match" (server "Match" [req "text" .text, offset]),
  opt "record" statusRecord]

def sent := server "Sent" [atCursor, opt "wait" waited]

def subscribed := server "Subscribed" [opt "sessions" (.array session), opt "next" .text,
  req "oldest" u64, req "latest" u64, opt "gap" .boolean]

def statusReason := choice "StatusReason"
  ([.report, .clear, .prompt, .exit, .restore, .evicted, .ack].map StatusReason.name)

def progressState := choice "ProgressState"
  ([.remove, .set, .error, .indeterminate, .pause].map Publication.Progress.name)

def eventBody (k : EventKind) : Shape :=
  let fields := match k with
    | .sessionCreated | .sessionChanged | .sessionExited => [req "session" session]
    | .sessionRemoved | .bell => [idField]
    | .programStatusChanged => [idField, req "record" statusRecord, req "reason" statusReason]
    | .programStatusRemoved => [idField, req "record_ids" strings, req "reason" statusReason]
    | .notification => [idField, req "title" .text, req "body" .text]
    | .progress => [idField, req "state" progressState, opt "progress" (.uint 8)]
    | .commandStarted => [idField, offset]
    | .commandEnded => [idField, offset, opt "exit" (.sint 32)]
    | .attachmentOpened => idField :: clientInfo
    | .attachmentClosed => [idField, channel, req "reason" .text]
  .record true (req "event" (.where_ (.tag k.name) .text) :: fields)

private def eventBranches (kinds : List EventKind) : Shape :=
  kinds.foldr (fun k rest => .either (eventBody k) rest) .never

def event := Shape.named "Event" (.both (.record true [seqField]) (eventBranches EventKind.all))

private theorem branch (ks : List EventKind) (v : Json) :
    (eventBranches ks).accepts .send v ↔
      ∃ k ∈ ks, (eventBody k).accepts .send v := by
  unfold eventBranches
  induction ks with
  | nil => simp [Shape.accepts]
  | cons k ks ih => simp [Shape.accepts, ih, or_and_right, exists_or]

theorem numbered (v : Json) :
    event.accepts .send v ↔
      (Shape.record true [seqField]).accepts .send v ∧
      ∃ k ∈ EventKind.all, (eventBody k).accepts .send v := by
  rw [event, Shape.accepts, Shape.accepts, Bool.and_eq_true, branch]

theorem eventTag (k : EventKind) (v : Json) (h : (eventBody k).accepts .send v) :
    v.member? "event" = some (.str k.name) := by
  unfold eventBody at h
  cases v <;> simp only [Shape.accepts, Bool.and_eq_true, Bool.false_eq_true,
    List.all_eq_true] at h
  rename_i fields
  have hx := h.2 _ List.mem_cons_self
  simp only [req] at hx
  change fields.lookup "event" = _
  cases hv : fields.lookup "event" with
  | none => simp [hv, Presence.accepts] at hx
  | some val =>
    cases val <;> simp [hv, Presence.accepts, Shape.accepts, Rule.holds] at hx
    rw [hx]

private def summaryField := req "summary" .text
private def nameField := req "name" .text

def methodInfo := server "MethodInfo" [nameField,
  req "class" (choice "Class" ([.read, .mutation, .stream].map MethodClass.name)),
  req "access" (choice "MethodAccess" ([.watch, .interact, .control].map MethodAccess.name)), summaryField,
  req "params" .any, req "result" .any, req "errors" (.array errorCode),
  req "examples" (.array (server "Example" [req "params" .any, req "result" .any]))]

def eventInfo := server "EventInfo" [nameField, summaryField, req "schema" .any,
  req "examples" (.array .any)]

def frameInfo := server "FrameInfo" [nameField, req "type" (.uint 8),
  req "direction" (choice "Direction" ([.client, .server].map Direction.name)), req "channel" .text,
  req "payload" (choice "Payload" ([.json, .raw, .empty].map PayloadKind.name)), summaryField, opt "schema" .any]

def errorInfo := server "ErrorInfo" [req "code" errorCode, summaryField]

private def versionFields := [req "protocol" u32, req "version" .text]
private def definitions := req "$defs" (.dict .any)

def description := server "Description" (versionFields ++ [req "method" methodInfo, definitions])

def catalog := server "Catalog" (versionFields ++ [req "methods" (.array methodInfo),
  req "events" (.array eventInfo), req "frames" (.array frameInfo),
  req "errors" (.array errorInfo), definitions])

def described := Shape.named "Described" (.union "method" "methods" description catalog)

def paramsShape : Method → Shape
  | .run => runParams
  | .follow => followParams
  | .stop | .inspect | .end | .remove => client "SessionParams" [sessionField]
  | .create => createParams
  | .list => listParams
  | .signal => client "SignalParams" [sessionField, req "signal" .text]
  | .label => client "LabelParams" [sessionField, req "label" .text]
  | .resize => resizeParams
  | .read => readParams
  | .tail => tailParams
  | .record => recordParams
  | .send => sendParams
  | .wait => waitParams
  | .cancel => client "CancelParams" [requestId]
  | .detach => client "DetachParams" [sessionField, channel, opt "reason" .text]
  | .subscribe => client "SubscribeParams" [opt "after" u64, opt "incarnation" .text]
  | .ack => client "AckParams" [sessionField, opt "record_ids" strings]
  | .describe => client "DescribeParams" [opt "method" .text]

def resultShape : Method → Shape
  | .run => started
  | .follow => progress
  | .stop | .end | .signal | .remove | .resize | .detach => server "Empty" []
  | .create | .inspect | .label => session
  | .list => page
  | .read => read
  | .tail => tail
  | .record => recorded
  | .send => sent
  | .wait => waited
  | .cancel => server "Cancelled" [req "cancelled" .boolean]
  | .subscribe => subscribed
  | .ack => server "Acked" [req "record_ids" strings]
  | .describe => described

def advertisedErrors (m : Method) : List ErrorCode :=
  .invalidRequest :: match m with
  | .run | .create => [.limitExceeded, .internal, .readOnly]
  | .follow => [.noSuchSession, .cancelled, .internal, .readOnly]
  | .stop => [.noSuchSession, .readOnly]
  | .list | .subscribe | .describe => []
  | .inspect => [.noSuchSession]
  | .end | .signal => [.noSuchSession, .notRunning, .signalFailed, .readOnly]
  | .remove => [.noSuchSession, .running, .internal, .readOnly]
  | .label => [.noSuchSession, .limitExceeded, .internal, .readOnly]
  | .resize => [.noSuchSession, .notRunning, .readOnly]
  | .read => [.noSuchSession, .scopeUnavailable, .internal]
  | .tail => [.noSuchSession, .internal, .limitExceeded]
  | .record | .ack => [.noSuchSession, .internal, .readOnly]
  | .send => [.noSuchSession, .notRunning, .inputOverflow, .cancelled, .internal, .limitExceeded, .readOnly]
  | .wait => [.noSuchSession, .notRunning, .cancelled, .limitExceeded, .readOnly]
  | .cancel => [.readOnly]
  | .detach => [.noSuchSession, .noSuchAttachment, .limitExceeded, .readOnly]

def frameShape : FrameKind → Option Shape
  | .hello => some hello
  | .request => some request
  | .open => some openParams
  | .viewport => some viewport
  | .welcome => some welcome
  | .reply => some reply
  | .event => some event
  | .error => some errorMessage
  | .attached => some attached
  | .resized => some resized
  | .exited => some exited
  | .gap => some gap
  | .closed => some closedNotice
  | .input | .close | .snapshot | .snapshotReady | .snapshotEnd | .output => none

def frame (mode : Mode) (k : FrameKind) (v : Json) : Bool :=
  (frameShape k).any fun s =>
    s.accepts mode (match mode, k with
      | .receive, .resized => resizedInput v
      | .receive, .hello => v.collapse
      | _, _ => v)

def params (mode : Mode) (m : Method) (v : Json) : Bool :=
  (paramsShape m).accepts mode (if mode = .receive then v.collapse else v)

def result (mode : Mode) (m : Method) (v : Json) : Bool :=
  (resultShape m).accepts mode v

theorem frameAgreement (k : FrameKind) :
    (frameShape k).isSome = true ↔ k.payloadKind = .json := by cases k <;> decide

theorem uniqueErrors (m : Method) : (advertisedErrors m).Nodup := by cases m <;> decide


def Shape.defs : Shape → List (String × Shape)
  | .named n s => (n, s) :: s.defs
  | .array s | .dict s | .where_ _ s => s.defs
  | .union _ _ l r | .either l r | .both l r => l.defs ++ r.defs
  | .record _ fields => fields.flatMap (fun f => f.type.defs)
  | _ => []
termination_by s => sizeOf s
decreasing_by
  all_goals try (simp <;> omega)
  rename_i hf
  have := List.sizeOf_lt_of_mem hf
  cases f; simp at this ⊢; omega

def methodDefs (m : Method) :=
  (paramsShape m).defs ++ (resultShape m).defs

def allDefs :=
  Method.all.flatMap methodDefs ++ (FrameKind.all.filterMap frameShape).flatMap Shape.defs

def describe (name : String) : Option (List String) := do
  let method ← Method.parse name
  return ((methodDefs method).map Prod.fst).eraseDups

theorem unknownMethod (name : String) :
    describe name = none ↔ Method.parse name = none := by
  unfold describe
  cases Method.parse name <;> simp

theorem describeExact (m : Method) :
    ∃ names, describe m.name = some names ∧
      ∀ n, n ∈ names ↔ ∃ s, (n,s) ∈ (paramsShape m).defs ∨ (n,s) ∈ (resultShape m).defs := by
  simp only [describe, (Method.parse_iff _ m).mpr rfl]
  refine ⟨_, rfl, fun n => ?_⟩
  simp [methodDefs, List.mem_eraseDups, List.mem_map, exists_or]

theorem describeSubset (m : Method) (d : String × Shape) (h : d ∈ methodDefs m) :
    d ∈ allDefs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, m.listed, h⟩)

theorem sendSelection (v : Json) (h : sendParams.accepts .send v) :
    ["text", "keys", "data"].countP (present v) = 1 ∧
    (present v "keys" → v.member? "paste" = none ∨ v.member? "paste" = some (.bool false)) := by
  change (Shape.named _ (.where_ .send _)).accepts .send v = true at h
  rw [Shape.accepts, Shape.accepts, Bool.and_eq_true] at h
  have rule := h.1
  rw [Rule.holds, Bool.and_eq_true, beq_iff_eq] at rule
  refine ⟨rule.1, fun presentKeys => ?_⟩
  have paste := rule.2
  simp [presentKeys] at paste
  split at paste <;> simp_all

theorem resizeChanges (v : Json) (h : resizeParams.accepts .send v) :
    present v "cols" ∨ present v "rows" ∨ present v "policy" := by
  change (Shape.named _ (.where_ (.oneOrMore ["cols", "rows", "policy"]) _)).accepts .send v = true at h
  rw [Shape.accepts, Shape.accepts, Bool.and_eq_true] at h
  simpa [Rule.holds, or_assoc] using h.1

def refPath (name : String) := "#/$defs/" ++ name

def refers (schema : Json) (name : String) : Prop :=
  (schema.field? "$ref").bind Json.string? = some (refPath name)

theorem resolves (name target : String) :
    refers (.obj [("$ref", .str (refPath name))]) target ↔ name = target := by
  simp [refers, Json.field?, Json.string?, refPath]

theorem sendData (id : String) (bytes : List UInt8) :
    params .send .send (.obj [("session", .str id), ("data", .str (Base64.encode bytes))]) := by
  simp [params, paramsShape, sendParams, client, Shape.accepts, Rule.holds, present,
    Json.member?, req, opt, sessionField, strict, Presence.accepts, knownKeys, List.lookup,
    Base64.decode_encode]

theorem followData (x : String) (fields : List (String × Json)) (data : fields.lookup "data" = some (.str x))
    (h : result .send .follow (.obj fields)) :
    ∃ bytes, x = Base64.encode bytes := by
  simp only [result, resultShape, progress, server, Shape.accepts, Bool.and_eq_true,
    List.all_eq_true] at h
  have hx := h.2 (req "data" .base64) (by simp)
  simp [req, data, Presence.accepts, Shape.accepts, Option.isSome_iff_exists, Base64.decode_iff] at hx
  exact hx

theorem helloShape (h : Connection.Hello) : hello.accepts .send (helloObject h) := by
  rcases h with ⟨_, e, _⟩
  cases e <;> simp [hello, client, peerFields, req, opt, strict, helloObject,
    peerObject, strings, u32, protocolVersion, Shape.accepts, knownKeys, Presence.accepts, List.lookup]

theorem requestShape (id : Int) (method : String) (params result : Json)
    (lo : -(2^63) ≤ id) (hi : id < 2^63) :
    frame .send .request (requestObject id method params) ∧
    frame .send .reply (replyObject id result) := by
  have anything (v : Json) :
      Presence.required.accepts .send (Shape.any.accepts .send) (some v) := by
    cases v <;> simp [Presence.accepts, Shape.accepts]
  simp [frame, frameShape, request, reply, requestId, client, server, req, requestObject,
    replyObject, Shape.accepts, knownKeys, List.lookup, anything]
  simp [Presence.accepts, Shape.accepts]
  exact ⟨lo, hi⟩

def limitsFit (l : Limits) : Prop := ∀ e ∈ limitValues l, (e.2 : Int) < 2^64

private theorem limitsShape (l : Limits) (fit : limitsFit l) :
    Presence.required.accepts .send (limits.accepts .send) (some (limitsObject l)) := by
  simp [limitsFit, limitValues, Limits.rows] at fit
  simp [limits, limitsObject, limitValues, Limits.rows, server, req, u64, Shape.accepts,
    knownKeys, Presence.accepts, List.lookup]
  exact fit

private theorem welcomeBody (w : Connection.Welcome) (l : Json)
    (version : w.version = protocolVersion)
    (nested : Presence.required.accepts .send (limits.accepts .send) (some l)) :
    frame .send .welcome (welcomeFields w l) := by
  simp [frame, frameShape, welcome, welcomeFields, version, peer, peerObject, protocolVersion,
    peerFields, strings, server, req, u32, knownKeys, Shape.accepts, List.lookup, nested]
  simp [Presence.accepts, Shape.accepts, knownKeys, List.lookup]

theorem welcomeShape (a : Authority) (s : Connection.Server) (fit : limitsFit s.limits) :
    frame .send .welcome (welcomeObject (Connection.welcome a s)) :=
  welcomeBody (Connection.welcome a s) _ rfl (limitsShape _ fit)

def requestHead? (j : Json) : Option Access.RequestHead := do
  guard (frame .receive .request j)
  let id ← (j.field? "id").bind Json.i64?
  let method ← (j.field? "method").bind Json.string?
  let params ← j.field? "params"
  return requestHead id method params

theorem requestAdmission (a : Authority) (here : List Access.OpenHandle)
    (id : Int) (method : String) (params : Json) (lo : -(2^63) ≤ id) (hi : id < 2^63) :
    let raw := requestObject id method params
    Connection.onRequest a here (some raw) (requestHead? raw) =
      .ok (Access.admit a here (requestHead id method params)) := by
  have sent : request.accepts .send (requestObject id method params) :=
    (requestShape id method params .null lo hi).1
  have received : frame .receive .request (requestObject id method params) := sentAccepted _ _ sent
  have header : requestHead? (requestObject id method params) = some (requestHead id method params) := by
    simp [requestHead?, received, (requestIdRoundTrip id method params .null lo hi).1]
    simp [requestObject, Json.field?, List.lookup, Json.string?, guard]
  simp [header, Connection.onRequest]

private def helloFields? (j : Json) : Option Connection.Hello := do
  let client ← j.field? "client"
  let name ← (client.field? "name").bind Json.string?
  let version ← (client.field? "version").bind Json.string?
  let capabilities ← match j.field? "capabilities" with
    | none => some Connection.defaultCapabilities
    | some (.arr xs) => xs.mapM Json.string?
    | _ => none
  return ⟨⟨name, version⟩, (j.field? "engine").bind Json.string?, capabilities⟩

def hello? (j : Json) : Option Connection.Hello :=
  let v := j.collapse
  if hello.accepts .receive v then helloFields? v else none

private theorem values (h : Connection.Hello) : helloFields? (helloObject h) = some h := by
  have strings (xs : List String) : (xs.map Json.str).mapM Json.string? = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, ih, Json.string?]
  rcases h with ⟨_, e, _⟩
  cases e <;> simp [helloFields?, helloObject, peerObject, Json.field?, List.lookup, Json.string?, strings]

private theorem collapsedHello (h : Connection.Hello) : (helloObject h).collapse = helloObject h := by
  rcases h with ⟨_, e, _⟩
  cases e <;> simp [helloObject, peerObject, Json.collapse, Function.comp_def] <;> rfl

theorem helloReceived (h : Connection.Hello) : hello? (helloObject h) = some h := by
  have received := sentAccepted _ _ (helloShape h)
  simp only [hello?, collapsedHello, received, ↓reduceIte, values]

theorem established (h : Connection.Hello) (a : Authority) (s : Connection.Server)
    (fit : limitsFit s.limits) :
    Connection.handshake a s (some (helloObject h)) (hello? (helloObject h)) =
      .ok (h, Connection.welcome a s) ∧
    frame .send .welcome (welcomeObject (Connection.welcome a s)) := by
  rw [helloReceived]
  exact ⟨handshake h a s, welcomeShape a s fit⟩

theorem errorShape (id : Option Int) (code : ErrorCode) (message : String)
    (fit : ∀ i ∈ id, -(2^63) ≤ i ∧ i < 2^63) :
    frame .send .error (errorObject id code message) := by
  have listed : code.name ∈ ErrorCode.all.map ErrorCode.name :=
    List.mem_map.mpr ⟨code, code.listed, rfl⟩
  cases id <;> simp [frame, frameShape, errorObject, errorMessage, errorCode, choice, server,
    opt, req, Shape.accepts, knownKeys, Presence.accepts, List.lookup, listed] at *
  exact fit

theorem pageShape (codec : Session → Json) (p : Pages.Page) :
    result .send .list (pageObject codec p) ↔
      ∀ s ∈ p.sessions, session.accepts .send (codec s) := by
  obtain ⟨_, _ | _⟩ := p <;>
    simp [result, resultShape, page, server, opt, req, pageFields, pageObject, knownKeys, Shape.accepts,
      Presence.accepts, List.lookup, List.all_eq_true]

theorem subscribedShape (codec : Session → Json) (cut : Journal.Cut) (body : Pages.Page ⊕ Bool) :
    result .send .subscribe (subscribedObject codec cut body) ↔
      (∀ p, body = .inl p → result .send .list (pageObject codec p)) ∧
      (cut.oldest : Int) < 2^64 ∧ (cut.latest : Int) < 2^64 := by
  rcases body with ⟨_, _ | _⟩ | gap <;>
    simp [result, resultShape, subscribed, server, u64, req, opt, pageFields, subscribedObject, knownKeys,
      Shape.accepts, Presence.accepts, List.lookup, List.all_eq_true, page, pageObject]

end V2.Payload

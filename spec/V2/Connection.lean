import V2.Access
import V2.Wire
import V2.Limits
import V2.Json

namespace V2.Connection

structure Peer where
  name : String
  version : String
  deriving DecidableEq, Repr

def defaultCapabilities : List String := []

structure Hello where
  client : Peer
  engine : Option String
  capabilities : List String
  deriving DecidableEq, Repr

structure Server where
  version : String
  engine : String
  incarnation : String
  limits : Limits
  deriving DecidableEq, Repr

structure Welcome where
  version : Nat
  server : Peer
  engine : String
  incarnation : String
  capabilities : List String
  limits : Limits
  deriving DecidableEq, Repr

def welcome (a : Authority) (server : Server) : Welcome :=
  ⟨protocolVersion, ⟨"clankermux", server.version⟩, server.engine, server.incarnation,
    if a.scope.isSome then ["session-scoped", "active-size"] else ["active-size"], server.limits⟩

inductive Stage where
  | awaiting
  | established (peer : Hello)
  | closed
  deriving DecidableEq, Repr

inductive Route where
  | hello
  | request
  | attach (kind : FrameKind) (channel : BitVec 32)
  | fatal (code : ErrorCode)
  | drop
  deriving DecidableEq, Repr

def route (stage : Stage) (h : Header) (controlBody : Nat) : Route :=
  if stage = .closed then .drop
  else if h.kind.direction = .server ∨ !h.kind.allowedOn h.channel ∨
      (h.kind.payloadKind = .json ∧ h.length.toNat > controlBody) then .fatal .protocolError
  else match stage, h.kind with
    | .awaiting, .hello => .hello
    | .established _, .request => .request
    | .established _, .hello => .fatal .protocolError
    | .established _, k => .attach k h.channel
    | _, _ => .fatal .protocolError

def handshake (a : Authority) (s : Server) (raw : Option Json) (decoded : Option Hello) :
    Except ErrorCode (Hello × Welcome) := do
  let some (.obj fields) := raw | throw .protocolError
  if ((Json.obj fields).field? "version" >>= Json.u64?) != some protocolVersion then
    throw .versionMismatch
  let some hello := decoded | throw .invalidRequest
  return (hello, welcome a s)

def establish (a : Authority) (s : Server) (raw : Option Json) (decoded : Option Hello) : Stage :=
  match handshake a s raw decoded with
  | .ok (hello, _) => .established hello
  | .error _ => .closed

def onRequest (a : Authority) (here : List Access.OpenHandle)
    (raw : Option Json) (decoded : Option Access.RequestHead) : Except ErrorCode Access.Decision :=
  match decoded with
  | some r => .ok (Access.admit a here r)
  | none =>
    match raw >>= (·.field? "id") >>= Json.i64? with
    | some id => .ok (.reject id .invalidRequest)
    | none => .error .invalidRequest

theorem scopeAdvertised (a : Authority) (s : Server) :
    "session-scoped" ∈ (welcome a s).capabilities ↔ a.scope.isSome := by
  have diff : "session-scoped" ≠ "active-size" := by decide
  cases h : a.scope <;> simp [welcome, h, diff]

theorem versionFirst (a : Authority) (s : Server) (fields : List (String × Json))
    (decoded : Option Hello)
    (h : ((Json.obj fields).field? "version").bind Json.u64? ≠ some protocolVersion) :
    handshake a s (some (.obj fields)) decoded = .error .versionMismatch := by
  simp [handshake]
  rw [ite_eq_right h]
  rfl

theorem accepted (a : Authority) (s : Server) (fields : List (String × Json)) (hello : Hello)
    (version : ((Json.obj fields).field? "version" >>= Json.u64?) = some protocolVersion) :
    handshake a s (some (.obj fields)) (some hello) = .ok (hello, welcome a s) := by
  simp [handshake, version]
  rfl

theorem helloOnce (a : Authority) (s : Server) (raw : Option Json) (decoded : Option Hello)
    (h : Header) (limit : Nat) :
    route (establish a s raw decoded) h limit ≠ .hello := by
  unfold establish route
  split <;> simp
  split
  · simp
  cases h.kind <;> simp


abbrev Channel := Option (Nat × Access.OpenHandle)

def live : Channel → Option Nat
  | none => none
  | some (id, h) => if h.finished || h.ending then none else some id

theorem closeDoesNotWrite (id : Nat) (h : Access.OpenHandle) :
    live (some (id, h)) = some id ↔ h.finished = false ∧ h.ending = false := by
  simp [live]

def deadline (accepted : Nat) (l : Limits) (stage : Stage) : Option Nat :=
  if stage = .awaiting then some (accepted + l.helloTimeout) else none

inductive Poll where
  | wait
  | read
  | stop (flush : Bool)
  deriving DecidableEq, Repr

def poll (stage : Stage) (writerClosed overflow shutdown expired ready : Bool) : Poll :=
  if stage == .closed || writerClosed then .stop true
  else if overflow then .stop false
  else if shutdown || (stage == .awaiting && expired) then .stop true
  else if ready then .read else .wait

theorem failedHelloStops (a : Authority) (s : Server) (raw : Option Json) (decoded : Option Hello)
    (code : ErrorCode) (failure : handshake a s raw decoded = .error code)
    (writerClosed overflow shutdown expired ready : Bool) :
    poll (establish a s raw decoded) writerClosed overflow shutdown expired ready = .stop true := by
  simp [establish, failure, poll]

theorem overflowStops (stage : Stage) (live : stage ≠ .closed) (shutdown expired ready : Bool) :
    poll stage false true shutdown expired ready = .stop false := by
  cases stage <;> simp_all [poll]

theorem timeoutFirst (ready : Bool) :
    poll .awaiting false false false true ready = .stop true := by simp [poll]

theorem timerDisabled (h : Hello) (closed overflow shutdown ready : Bool) :
    poll (.established h) closed overflow shutdown true ready =
      poll (.established h) closed overflow shutdown false ready := by simp [poll]

theorem requestId (a : Authority) (here : List Access.OpenHandle) (raw : Option Json)
    (id : Int) (got : ((raw.bind (·.field? "id")).bind Json.i64?) = some id) :
    onRequest a here raw none = .ok (.reject id .invalidRequest) := by
  simp [onRequest, Option.bind_eq_bind, got]

theorem fatalEnvelope (a : Authority) (here : List Access.OpenHandle) (raw : Option Json) :
    onRequest a here raw none = .error .invalidRequest ↔
      ((raw.bind (·.field? "id")).bind Json.i64?) = none := by
  simp only [onRequest, Option.bind_eq_bind]
  split <;> simp [*]


end V2.Connection

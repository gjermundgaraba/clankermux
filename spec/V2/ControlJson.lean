import V2.Connection

namespace V2.Payload

def peerObject (p : Connection.Peer) : Json :=
  .obj [("name", .str p.name), ("version", .str p.version)]

def helloObject (h : Connection.Hello) : Json :=
  .obj ([("version", .int protocolVersion), ("client", peerObject h.client)] ++
    h.engine.toList.map (fun engine => ("engine", .str engine)) ++
    [("capabilities", .arr (h.capabilities.map .str))])

def limitValues (l : Limits) : List (String × Nat) := [
  ("max_frame", l.maxFrame), ("control_body", l.controlBody), ("ring", l.ring),
  ("input_queue", l.inputQueue), ("scrollback", l.scrollback), ("continuation", l.continuation),
  ("label", l.label), ("text", l.text), ("markers", l.markers), ("records", l.records),
  ("commands", l.commands), ("page", l.page), ("hello_timeout", l.helloTimeout),
  ("remove_grace", l.removeGrace), ("events", l.events), ("attachments", l.attachments)]

def limitsObject (l : Limits) : Json :=
  .obj ((limitValues l).map fun (k, n) => (k, .int n))

def welcomeFields (w : Connection.Welcome) (limits : Json) : Json :=
  .obj [("version", .int w.version), ("server", peerObject w.server),
    ("engine", .str w.engine), ("incarnation", .str w.incarnation),
    ("capabilities", .arr (w.capabilities.map .str)), ("limits", limits)]

def welcomeObject (w : Connection.Welcome) : Json := welcomeFields w (limitsObject w.limits)

def requestObject (id : Int) (method : String) (params : Json) : Json :=
  .obj [("id", .int id), ("method", .str method), ("params", params)]

def requestHead (id : Int) (method : String) (params : Json) : Access.RequestHead :=
  ⟨id, method, (params.collapse.member? "session").bind Json.string?⟩

def replyObject (id : Int) (result : Json) : Json :=
  .obj [("id", .int id), ("result", result)]

theorem survivingSession (id : Int) (method : String) (fields : List (String × Json)) (s : String) :
    (requestHead id method (.obj (fields ++ [("session", .str s)]))).session = some s := by
  simp only [requestHead, Json.collapsedMember, Json.lastMember]
  simp [Json.collapse, Json.string?]

theorem requestIdRoundTrip (id : Int) (method : String) (params result : Json)
    (lo : -(2^63) ≤ id) (hi : id < 2^63) :
    ((requestObject id method params).field? "id").bind Json.i64? = some id ∧
    ((replyObject id result).field? "id").bind Json.i64? = some id := by
  simp [requestObject, replyObject, Json.field?, List.lookup, Json.i64?]
  exact ⟨lo, hi⟩

theorem versionSent (h : Connection.Hello) :
    ((helloObject h).field? "version").bind Json.u64? = some protocolVersion := by
  rcases h with ⟨_, e, _⟩
  cases e <;> simp [helloObject, Json.field?, List.lookup, Json.u64?, protocolVersion]

theorem handshake (h : Connection.Hello) (a : Authority) (server : Connection.Server) :
    Connection.handshake a server (some (helloObject h)) (some h) =
      .ok (h, Connection.welcome a server) :=
  Connection.accepted a server _ h (versionSent h)

end V2.Payload

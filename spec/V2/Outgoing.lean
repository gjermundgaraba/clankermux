import V2.Connection

namespace V2.Client.Outgoing

def limit (control frame : Nat) := min (min control frame) (2^32 - 1)

def fits (control frame usize bytes : Nat) := bytes ≤ cap (limit control frame) usize

instance (c f u b : Nat) : Decidable (fits c f u b) := inferInstanceAs (Decidable (b ≤ _))

theorem bounds (c f u b : Nat) :
    fits c f u b ↔ b ≤ c ∧ b ≤ f ∧ b < 2^32 ∧ b ≤ u := by
  unfold fits cap limit
  omega

def header (channel : BitVec 32) (bytes : WireBytes) : Header :=
  ⟨.request,channel,BitVec.ofNat 32 bytes.length⟩

def packed (channel : BitVec 32) (bytes : WireBytes) := encodeHeader (header channel bytes) ++ bytes

theorem routed (c f u : Nat) (body : WireBytes) (peer : Connection.Hello)
    (yes : fits c f u body.length) :
    parseFrame (packed 0 body) f = .ok (header 0 body,body) ∧
    Connection.route (.established peer) (header 0 body) c = .request := by
  obtain ⟨control,frame,size,_⟩ := (bounds c f u _).mp yes
  have len : (header 0 body).length.toNat = body.length := by
    simp [header,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
  refine ⟨frameRoundTrip _ _ _ (by rw [len];exact frame) len,?_⟩
  simp [Connection.route,header,FrameKind.direction,FrameKind.allowedOn,FrameKind.channelKind,
    FrameKind.payloadKind,Nat.mod_eq_of_lt size,Nat.not_lt.mpr control]

inductive Failure where
  | size (bytes limit : Nat)
  | ended (key : Nat)
  | serialize (cause : String)
  | protocol (text : String)
  deriving DecidableEq

def check (c f u : Nat) (prior : Option Nat) (encoded : Except String WireBytes) :
    Except Failure WireBytes :=
  match encoded with
  | .error e => .error (.serialize e)
  | .ok bytes =>
    if fits c f u bytes.length then .ok (packed 0 bytes)
    else .error (match prior with
      | some reason => .ended reason
      | none => .size bytes.length (limit c f))

theorem exact (f u : Nat) (prior : Option Nat) (bytes : WireBytes)
    (frame : bytes.length ≤ f) (width : bytes.length < 2^32) (size : bytes.length ≤ u) :
    check bytes.length f u prior (.ok bytes) = .ok (packed 0 bytes) := by
  simp [check,bounds,frame,width,size]

inductive Registration where
  | stopped (error : Nat)
  | busy
  | claim
  deriving DecidableEq

def register (prior : Option Nat) (occupied : Bool) :=
  match prior with
  | some e => Registration.stopped e
  | none => if occupied then .busy else .claim

theorem available (prior : Option Nat) (occupied : Bool) :
    register prior occupied = .claim ↔ prior = none ∧ occupied = false := by
  cases prior <;> cases occupied <;> simp [register]

inductive Pending where
  | untouched | inserted | remove
  deriving DecidableEq

def pending (closed sent : Bool) :=
  if closed then Pending.untouched else if sent then .inserted else .remove

theorem cleanup (closed sent : Bool) :
    pending closed sent = .remove ↔ closed = false ∧ sent = false := by
  cases closed <;> cases sent <;> decide

end V2.Client.Outgoing

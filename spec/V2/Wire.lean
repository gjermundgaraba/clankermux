module
public import V2.Limits
@[expose] public section

namespace V2

inductive FrameKind where
  | hello | request | open | input | viewport | close
  | welcome | reply | event | error | attached | snapshot | snapshotReady | snapshotEnd
  | output | resized | exited | gap | closed
  deriving DecidableEq, Repr

inductive Direction where
  | client | server
  deriving DecidableEq, Repr

inductive ChannelKind where
  | control | attachment | either
  deriving DecidableEq, Repr

inductive PayloadKind where
  | json | raw | empty
  deriving DecidableEq, Repr

def Direction.name : Direction → String
  | .client => "client"
  | .server => "server"

def PayloadKind.name : PayloadKind → String
  | .json => "json"
  | .raw => "raw"
  | .empty => "empty"

def FrameKind.all : List FrameKind :=
  [.hello, .request, .open, .input, .viewport, .close,
   .welcome, .reply, .event, .error, .attached, .snapshot, .snapshotReady, .snapshotEnd,
   .output, .resized, .exited, .gap, .closed]

def FrameKind.tag : FrameKind → BitVec 8
  | .hello => 0x01
  | .request => 0x02
  | .open => 0x10
  | .input => 0x11
  | .viewport => 0x12
  | .close => 0x13
  | .welcome => 0x81
  | .reply => 0x82
  | .event => 0x83
  | .error => 0x8f
  | .attached => 0x90
  | .snapshot => 0x91
  | .snapshotReady => 0x92
  | .snapshotEnd => 0x93
  | .output => 0x94
  | .resized => 0x95
  | .exited => 0x96
  | .gap => 0x97
  | .closed => 0x99

def FrameKind.name : FrameKind → String
  | .hello => "HELLO"
  | .request => "REQUEST"
  | .open => "OPEN"
  | .input => "INPUT"
  | .viewport => "VIEWPORT"
  | .close => "CLOSE"
  | .welcome => "WELCOME"
  | .reply => "REPLY"
  | .event => "EVENT"
  | .error => "ERROR"
  | .attached => "ATTACHED"
  | .snapshot => "SNAPSHOT"
  | .snapshotReady => "SNAPSHOT_READY"
  | .snapshotEnd => "SNAPSHOT_END"
  | .output => "OUTPUT"
  | .resized => "RESIZED"
  | .exited => "EXITED"
  | .gap => "GAP"
  | .closed => "CLOSED"

def FrameKind.direction : FrameKind → Direction
  | .hello | .request | .open | .input | .viewport | .close => .client
  | _ => .server

def FrameKind.channelKind : FrameKind → ChannelKind
  | .hello | .request | .welcome | .reply | .event => .control
  | .error => .either
  | _ => .attachment

def FrameKind.allowedOn (k : FrameKind) (channel : BitVec 32) : Bool :=
  match k.channelKind with
  | .control => channel == 0
  | .attachment => channel != 0
  | .either => true

def FrameKind.payloadKind : FrameKind → PayloadKind
  | .input | .snapshot | .output => .raw
  | .close | .snapshotReady | .snapshotEnd => .empty
  | _ => .json

def decodeTag (b : BitVec 8) : Option FrameKind :=
  FrameKind.all.find? fun k => k.tag == b

theorem FrameKind.listed (k : FrameKind) : k ∈ all := by cases k <;> decide

theorem FrameKind.uniqueNames : (all.map name).Nodup := by decide

theorem FrameKind.serverBit (k : FrameKind) :
    k.tag.getLsbD 7 = true ↔ k.direction = .server := by cases k <;> decide

theorem decodeTag_iff (b : BitVec 8) (k : FrameKind) :
    decodeTag b = some k ↔ k.tag = b := by
  constructor
  · intro h
    exact eq_of_beq (List.find?_some (p := fun t : FrameKind => t.tag == b) h)
  · rintro rfl
    cases k <;> rfl

abbrev WireBytes := List (BitVec 8)

structure Header where
  kind : FrameKind
  channel : BitVec 32
  length : BitVec 32
  deriving DecidableEq, Repr

inductive FrameError where
  | short
  | unknownType (tag : BitVec 8)
  | tooLong (length : BitVec 32) (maxFrame : Nat)
  | lengthMismatch (length : BitVec 32) (payload : Nat)
  deriving DecidableEq, Repr

def wordBytes (x : BitVec 32) : WireBytes :=
  [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8]

inductive HeaderField where
  | type | flags | channel | length

def headerParts (h : Header) : List (HeaderField × WireBytes) :=
  [(.type, [h.kind.tag]), (.flags, [0]),
   (.channel, wordBytes h.channel), (.length, wordBytes h.length)]

def encodeHeader (h : Header) : WireBytes := (headerParts h).flatMap Prod.snd

def parseHeader (bytes : WireBytes) (maxFrame : Nat) : Except FrameError Header :=
  match bytes with
  | tag :: _ :: rest => match rest with
    | a :: b :: c :: d :: e :: f :: g :: i :: _ =>
      match decodeTag tag with
      | none => .error (.unknownType tag)
      | some kind =>
        let length := i ++ g ++ f ++ e
        if length.toNat > maxFrame then .error (.tooLong length maxFrame)
        else .ok ⟨kind, d ++ c ++ b ++ a, length⟩
    | _ => .error .short
  | _ => .error .short

def parseFrame (bytes : WireBytes) (maxFrame : Nat) : Except FrameError (Header × WireBytes) := do
  let h ← parseHeader bytes maxFrame
  let payload := bytes.drop headerLen
  if h.length.toNat = payload.length then return (h, payload)
  else throw (.lengthMismatch h.length payload.length)

theorem headerWidths (h : Header) :
    (headerParts h).map (fun (field, bytes) => (field, bytes.length)) =
      [(.type, 1), (.flags, 1), (.channel, 4), (.length, 4)] := rfl

theorem headerLength (h : Header) : (encodeHeader h).length = headerLen := rfl

theorem shortHeader (bytes : WireBytes) (maxFrame : Nat) (h : bytes.length < headerLen) :
    parseHeader bytes maxFrame = .error .short := by
  unfold parseHeader
  unfold headerLen at h
  split
  · split
    · simp at h; omega
    · rfl
  · rfl

theorem flagsIgnored (tag f g : BitVec 8) (rest : WireBytes) (maxFrame : Nat) :
    parseHeader (tag :: f :: rest) maxFrame = parseHeader (tag :: g :: rest) maxFrame := by
  rfl

theorem wordRoundTrip (x : BitVec 32) :
    x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 = x := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem bytesRoundTrip (a b c d : BitVec 8) : wordBytes (d ++ c ++ b ++ a) = [a, b, c, d] := by
  unfold wordBytes
  repeat first | rw [BitVec.extractLsb'_append_eq_right] | rw [BitVec.extractLsb'_append_eq_left] |
    rw [BitVec.extractLsb'_append_eq_of_le (by decide)]

theorem headerRoundTrip (h : Header) (payload : WireBytes) (maxFrame : Nat) :
    parseHeader (encodeHeader h ++ payload) maxFrame =
      if h.length.toNat > maxFrame then .error (.tooLong h.length maxFrame) else .ok h := by
  simp [encodeHeader, headerParts, wordBytes, parseHeader, (decodeTag_iff h.kind.tag h.kind).mpr rfl, wordRoundTrip]

theorem frameRoundTrip (h : Header) (payload : WireBytes) (maxFrame : Nat)
    (fits : h.length.toNat ≤ maxFrame) (size : h.length.toNat = payload.length) :
    parseFrame (encodeHeader h ++ payload) maxFrame = .ok (h, payload) := by
  unfold parseFrame
  rw [headerRoundTrip, ite_eq_right (Nat.not_lt_of_ge fits)]
  change (if h.length.toNat = payload.length then Except.ok (h, payload)
    else Except.error (FrameError.lengthMismatch h.length payload.length)) = _
  rw [ite_eq_left size]

end V2

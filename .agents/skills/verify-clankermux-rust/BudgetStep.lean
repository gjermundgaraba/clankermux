import Budget
import V2.Traffic
import V2.Discovery

open Aeneas Aeneas.Std Result

namespace Budget
open entry.journal entry.proto.message

abbrev EncodedCall := Call × List UInt8

def frame (k : V2.FrameKind) (j : V2.Json) (bytes : List UInt8) :=
  let body := j.compact.toByteArray.data.toList
  body.length < 2^32 ∧
    bytes.map UInt8.toBitVec =
      V2.encodeHeader ⟨k, 0, BitVec.ofNat 32 body.length⟩ ++ body.map UInt8.toBitVec

def MatchesSelection (limit : Nat) (call : Call) (bytes : List UInt8) : Prop :=
  match call with
  | .Send f => bytes = f.val.map (fun b => UInt8.ofBitVec b.bv)
  | .Reply id s =>
    ∃ w : gate.Writer, ∃ body a actual, w.max_frame.val = limit ∧
      replyJson (.Reply id s) = some body ∧ Encoded w.reply body.bytes ∧
      (body.bytes > limit → Encoded w.error (oversizeError id.val).bytes) ∧
      replyCall w call = ok a ∧ selectedBody a = some actual ∧
      frame (match a with | .Ok _ => .reply | .Err _ => .error) actual bytes
  | .Reject id .InvalidRequest msg =>
    ∃ (w : gate.Writer) (e : gate.proto.message.ErrorMessage),
      w.max_frame.val = limit ∧
      Encoded w.error (V2.Payload.errorObject (some id.val) .invalidRequest msg).bytes ∧
      w.reject id (.InvalidRequest, msg) = ok (false, .Error, 0#u32, e) ∧
      frame .error (V2.Payload.errorObject (e.id.map (·.val)) (Admission.error e.code) e.message) bytes
  | .Reject _ _ _ => False

def Step (writer limit : Nat) (call : Call) (observed : Option Bool)
    (delta : V2.Writer.Delta EncodedCall) : Prop :=
  delta.matches writer (call, delta.value.2) observed ∧ MatchesSelection limit call delta.value.2

theorem issued {key limit : Nat} {call : Call} {observed : Option Bool}
    {delta : V2.Writer.Delta EncodedCall} {bytes : List UInt8}
    (selected : MatchesSelection limit call bytes) (same : delta.matches key (call, bytes) observed) :
    Step key limit call observed delta := by
  have eq : delta.value.2 = bytes := congrArg Prod.snd same.2.1
  rw [Step, eq]
  exact ⟨same, selected⟩

def selectedKind (limit : Nat) (body : V2.Json) : V2.FrameKind :=
  if body.bytes ≤ limit then .reply else .error

def selectedJson (limit : Nat) (id : Int) (body : V2.Json) : V2.Json :=
  if body.bytes ≤ limit then body else replaced limit id

theorem selectedShape (limit : Nat) (id : Std.I64) (payload : V2.Json) :
    let body := V2.Payload.replyObject id.val payload
    V2.Payload.frame .send (selectedKind limit body) (selectedJson limit id.val body) := by
  intro body
  unfold selectedKind selectedJson
  split
  · exact (V2.Payload.requestShape id.val "subscribe" (.obj []) payload id.hmin id.hmax).2
  · apply V2.Payload.errorShape
    intro i hi
    obtain rfl := Option.mem_some_iff.mp hi
    exact ⟨id.hmin, id.hmax⟩

theorem packetChoice {key limit : Nat} (id : Std.I64) (s : entry.proto.message.Subscribed)
    (body : V2.Json) (delta : V2.Writer.Delta EncodedCall)
    (wire : Step key limit (.Reply id s) none delta)
    (value : replyJson (.Reply id s) = some body) :
    frame (selectedKind limit body) (selectedJson limit id.val body) delta.value.2 := by
  unfold selectedKind selectedJson
  obtain ⟨_, w, b, attempt, actual, maxFrame, eq, encoded, err, called, chosen, bytes⟩ := wire
  rw [value, Option.some.injEq] at eq
  subst b
  subst limit
  rw [replyCall, reply w id s encoded err, ok.injEq] at called
  split
  next small =>
    rw [ite_eq_left small] at called
    subst attempt
    simp [selectedBody, value] at chosen
    subst actual
    exact bytes
  next large =>
    rw [ite_eq_right large] at called
    subst attempt
    simp [selectedBody, Admission.error] at chosen
    subst actual
    exact bytes

theorem frameCharge (k : V2.FrameKind) (j : V2.Json) (bytes : List UInt8)
    (framed : frame k j bytes) : bytes.length = V2.headerLen + j.bytes := by
  have count := congrArg List.length framed.2
  simpa [V2.headerLength, V2.Json.bytes] using count

def diagnostic (limit : Nat) (id : Int) (msg : String) : V2.Json :=
  let size := (V2.Payload.errorObject (some id) .invalidRequest msg).bytes
  V2.Payload.errorObject (some id) .invalidRequest
    (V2.Writing.detail limit size msg "error details exceed max_frame")

theorem replyCharge {key limit : Nat} (id : Std.I64) (s : Subscribed)
    (body : V2.Json) (delta : V2.Writer.Delta EncodedCall)
    (wire : Step key limit (.Reply id s) none delta)
    (value : replyJson (.Reply id s) = some body) :
    delta.value.2.length = V2.headerLen + (selectedJson limit id.val body).bytes :=
  frameCharge _ _ _ (packetChoice id s body delta wire value)

end Budget

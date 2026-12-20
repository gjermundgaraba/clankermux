import V2.ErrorJson

namespace V2.Writing

def reply {T : Type} (limit size : Nat) (id : Int) (payload : T) :
    Int × Except ErrorCode T :=
  (id, if size ≤ limit then .ok payload else .error .limitExceeded)

theorem fits {T : Type} (limit size : Nat) (id : Int) (payload : T) :
    reply limit size id payload = (id, .ok payload) ↔ size ≤ limit := by
  unfold reply
  split <;> simp [*]

theorem oversized {T : Type} (limit size : Nat) (id : Int) (payload : T) (b : limit < size) :
    reply limit size id payload = (id, .error .limitExceeded) := by
  simp [reply, b]

inductive Context where
  | fatal
  | request (id : Int)
  | attachment (channel : BitVec 32)
  deriving DecidableEq

def target : Context → BitVec 32 × Option Int × Bool
  | .fatal => (0, none, true)
  | .request id => (0, some id, false)
  | .attachment ch => (ch, none, false)

theorem distinct (id : Int) (ch : BitVec 32) :
    target .fatal ≠ target (.request id) ∧
    target (.attachment ch) ≠ target (.request id) ∧
    target .fatal ≠ target (.attachment ch) := by simp [target]

open V2.Payload

def detail (limit original : Nat) (message fallback : String) : String :=
  if original ≤ limit then message else fallback

theorem fallbackOverhead (id : Int) (limit : Nat) :
    let size := (errorObject (some id) .limitExceeded "reply exceeds max_frame").bytes
    let msg := detail limit size "reply exceeds max_frame" "error details exceed max_frame"
    (errorObject (some id) .limitExceeded msg).bytes =
      if size ≤ limit then size else size + 7 := by
  intro size msg
  unfold msg detail
  split
  · rfl
  · have extra : (V2.Json.quoted "error details exceed max_frame").utf8ByteSize =
        (V2.Json.quoted "reply exceeds max_frame").utf8ByteSize + 7 := by decide +kernel
    simp [size, errorObject, V2.Json.bytes, V2.Json.compact, extra]
    omega

end V2.Writing

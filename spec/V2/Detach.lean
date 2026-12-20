import V2.AttachmentEnd
import V2.Json
import V2.Limits

namespace V2.Detach

def detached (input : ByteArray) (decoded : Option (String × Option String)) : Option (Option String) :=
  match String.fromUTF8? input, decoded with
  | some _, some (reason, text) => if reason = AttachmentEnd.Reason.detached.name then some text else none
  | _, _ => none

def ending (msg : Option String) : Json :=
  .obj ([("reason", .str AttachmentEnd.Reason.detached.name)] ++ msg.toList.map (fun s => ("message", .str s)))

def fullMessage := "attachment queue full; fresh OPEN required"

def failure (code : ErrorCode) (message : String) : Json :=
  .obj [("code", .str code.name), ("message", .str message)]

def loss := failure .tooSlow fullMessage

def allowed (msg : Option String) :=
  if (ending msg).bytes ≤ loss.bytes then msg else none

theorem sizes : (ending none).bytes = 21 ∧ loss.bytes = 74 := by
  simp [Json.bytes, ending, loss, failure, Json.compact]
  decide +kernel

theorem fits (msg : Option String) : (ending (allowed msg)).bytes ≤ loss.bytes := by
  unfold allowed
  split
  · assumption
  · rw [sizes.1, sizes.2]
    decide

theorem preserves (text : String) :
    allowed (some text) = some text ↔ (ending (some text)).bytes ≤ 74 := by
  simp [allowed, sizes.2]

inductive Offer where
  | admitted | full | closed

inductive Delivery where
  | original | overflow (text : Option String) | tooSlow | none

def dispatch (offer : Offer) (input : ByteArray) (decoded : Option (String × Option String)) : Delivery :=
  match offer with
  | .admitted => .original
  | .closed => .none
  | .full =>
    match detached input decoded with
    | some text => .overflow (allowed text)
    | none => .tooSlow

theorem full (bytes : ByteArray) (msg : Option String) (valid : (String.fromUTF8? bytes).isSome) :
    dispatch .full bytes (some ("detached", msg)) = .overflow (allowed msg) := by
  cases h : String.fromUTF8? bytes
  · simp [h] at valid
  · simp [dispatch, detached, AttachmentEnd.Reason.name, h]

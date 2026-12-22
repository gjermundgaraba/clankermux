import V2.Connection
import V2.Outbox

namespace V2.Client.CloseOffer
open Inbox Detach

def header (channel : BitVec 32) : Header := ⟨.close,channel,0⟩
def packet (channel : BitVec 32) := encodeHeader (header channel)

def attempt (alive closed : Bool) (available : Option Nat) (posted : Bool) (cost : Nat) :=
  if alive then admit closed available cost posted else Offer.closed

theorem exact (channel : BitVec 32) (peer : Connection.Hello) (control maximum : Nat)
    (registered : channel ≠ 0#32) :
    (packet channel).length = headerLen ∧
    parseFrame (packet channel) maximum = .ok (header channel, []) ∧
    Connection.route (.established peer) (header channel) control = .attach .close channel := by
  refine ⟨headerLength _,?_,?_⟩
  · exact frameRoundTrip _ _ _ (Nat.zero_le _) rfl
  · simp [Connection.route,header,FrameKind.direction,FrameKind.allowedOn,FrameKind.channelKind,
      FrameKind.payloadKind,registered]

theorem attempted (alive closed : Bool) (available : Option Nat) (posted : Bool) (n : Nat) :
    attempt alive closed available posted n = .admitted ↔
      alive ∧ ¬closed ∧ reserved available n ∧ posted := by
  cases alive <;> cases closed <;> cases posted <;> cases enough : reserved available n <;>
    simp [attempt,admit,enough]

end V2.Client.CloseOffer

import V2.Inbox

namespace V2.Client.Arrival
open Detach

def takeReply {K T : Type} [BEq K] (pending : List (K × T)) (id : K) :=
  ((pending.find? fun p => p.1 == id).map Prod.snd,
    pending.filter fun p => p.1 != id)

theorem ignored {K T : Type} [BEq K] [LawfulBEq K] (pending : List (K × T)) (id : K)
    (absent : ∀ tx, (id,tx) ∉ pending) : takeReply pending id = (none,pending) := by
  simp [takeReply]
  grind

theorem once {K T : Type} [BEq K] [LawfulBEq K] (pending : List (K × T)) (id : K) :
    let after := (takeReply pending id).2
    takeReply after id = (none,after) := by
  intro after
  apply ignored
  intro tx
  simp [after,takeReply]

def channelError {K T E : Type} [BEq K] (pending : List (K × T)) (id : Option K) (reason : E) :
    Except E (Option (T × E) × List (K × T)) :=
  match id with
  | none => .error reason
  | some k =>
    let (recipient,rest) := takeReply pending k
    .ok (recipient.map (·,reason),rest)

theorem addressed :
    let pending := [(7,20),(8,30)]
    channelError pending (some 7) "cancelled" = .ok (some (20,"cancelled"),[(8,30)]) ∧
    channelError pending (some 9) "cancelled" = .ok (none,pending) ∧
    channelError pending none "protocol_error" = .error "protocol_error" := by
  exact ⟨rfl,rfl,rfl⟩

def capacity := 1024 * 1024
def diagnostic := "event queue full; reconnect and resubscribe, with fresh OPENs"

def listen {T : Type} (ended : Bool) (before : Option T) (created : T) :=
  if ended then before else some created

def receive {T : Type} (sender : T) : Offer → Option T × Option String
  | .admitted => (some sender,none)
  | .closed => (none,none)
  | .full => (some sender,some diagnostic)

theorem dropped {T : Type} (sender : T) (offer : Offer) :
    (receive sender offer).1 = none ↔ offer = .closed := by
  cases offer <;> simp [receive]

theorem localLoss {T : Type} (sender : T) (offer : Offer) :
    (receive sender offer).2 = some diagnostic ↔ offer = .full := by
  cases offer <;> simp [receive]

end V2.Client.Arrival

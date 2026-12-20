import V2.Carrier

namespace V2.Carrier

inductive Message where
  | binary (bytes : WireBytes)
  | ping | pong | close | text | raw

inductive Inbound where
  | ignore | end | protocolError
  | frame (header : Header) (body : WireBytes)

def inbound (maxFrame : Nat) : Message → Inbound
  | .binary bytes =>
    match parseFrame bytes maxFrame with
    | .ok (header, body) => .frame header body
    | .error _ => .protocolError
  | .ping | .pong => .ignore
  | .close => .end
  | .text | .raw => .protocolError

def read (maxFrame : Nat) : List Message → Inbound
  | [] => .end
  | m :: rest =>
    match inbound maxFrame m with
    | .ignore => read maxFrame rest
    | event => event

theorem controls (maxFrame : Nat) (prior rest : List Message)
    (keep : ∀ m ∈ prior, m = .ping ∨ m = .pong) :
    read maxFrame (prior ++ rest) = read maxFrame rest := by
  induction prior with
  | nil => rfl
  | cons m ms ih =>
    rcases keep m (by simp) with rfl | rfl <;>
      exact ih (fun x h => keep x (List.mem_cons_of_mem _ h))

theorem exact (maxFrame : Nat) (bytes : WireBytes) :
    inbound maxFrame (.binary bytes) = .protocolError ↔ ∃ error, parseFrame bytes maxFrame = .error error := by
  unfold inbound
  cases h : parseFrame bytes maxFrame <;> simp [h]

end V2.Carrier

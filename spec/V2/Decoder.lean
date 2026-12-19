module
public import V2.Wire
@[expose] public section

namespace V2.Decoder

inductive Action where
  | push (bytes : WireBytes)
  | poll (maxFrame : Nat)
  deriving DecidableEq, Repr

inductive Observation where
  | pending
  | frame (header : Header) (payload : WireBytes)
  | failed (error : FrameError)
  deriving DecidableEq, Repr

def poll (xs : WireBytes) (m : Nat) : Observation :=
  match parseHeader xs m with
  | .error .short => .pending
  | .error e => .failed e
  | .ok h =>
    let body := xs.drop headerLen
    if body.length < h.length.toNat then .pending
    else .frame h (body.take h.length.toNat)

def remaining (xs : WireBytes) : Observation → WireBytes
  | .frame _ body => xs.drop (headerLen + body.length)
  | _ => xs

def run (xs : WireBytes) : List Action → List Observation × WireBytes
  | [] => ([], xs)
  | .push bytes :: more => run (xs ++ bytes) more
  | .poll m :: more =>
    let o := poll xs m
    match o with
    | .failed e => ([.failed e], xs)
    | _ =>
      let (observations, tail) := run (remaining xs o) more
      (o :: observations, tail)

theorem splitPush (xs a b : WireBytes) (more : List Action) :
    run xs (.push a :: .push b :: more) = run xs (.push (a ++ b) :: more) := by
  simp [run, List.append_assoc]

theorem short (xs : WireBytes) (m : Nat) (h : xs.length < headerLen) : poll xs m = .pending := by
  rw [poll, shortHeader xs m h]

theorem complete (h : Header) (body tail : WireBytes) (m : Nat)
    (fits : h.length.toNat ≤ m) (size : h.length.toNat = body.length) :
    poll (encodeHeader h ++ body ++ tail) m = .frame h body ∧
    remaining (encodeHeader h ++ body ++ tail) (.frame h body) = tail := by
  rw [List.append_assoc, poll, headerRoundTrip, ite_eq_right (Nat.not_lt_of_ge fits)]
  have drop (xs : WireBytes) : (encodeHeader h ++ xs).drop headerLen = xs := rfl
  simp [remaining, ← List.drop_drop, drop, size]

theorem incomplete (h : Header) (body : WireBytes) (m : Nat)
    (fits : h.length.toNat ≤ m) (size : body.length < h.length.toNat) :
    poll (encodeHeader h ++ body) m = .pending := by
  rw [poll, headerRoundTrip, ite_eq_right (Nat.not_lt_of_ge fits)]
  change (if body.length < h.length.toNat then Observation.pending else _) = _
  rw [ite_eq_left size]

theorem overLimit (h : Header) (body : WireBytes) (m : Nat) (more : List Action)
    (exceeds : m < h.length.toNat) :
    run (encodeHeader h ++ body) (.poll m :: more) =
      ([.failed (.tooLong h.length m)], encodeHeader h ++ body) := by
  rw [run]
  simp [poll, headerRoundTrip, exceeds]

theorem pending (h : Header) (body : WireBytes) (m : Nat) (more : List Action)
    (fits : h.length.toNat ≤ m) (size : body.length < h.length.toNat) :
    run (encodeHeader h ++ body) (.poll m :: more) =
      let later := run (encodeHeader h ++ body) more
      (.pending :: later.1, later.2) := by
  simp [run, incomplete h body m fits size, remaining]

end V2.Decoder

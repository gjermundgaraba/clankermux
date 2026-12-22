import V2.Inbox

namespace V2.Client.Outbox
open V2.Detach V2.Inbox

def capacity := 4 * 1024 * 1024

inductive Event where
  | status (routes : Nat)
  | cancel (routes : Nat) (message : String)
  deriving DecidableEq

inductive Outcome (E : Type) where
  | sent
  | refused (reason : E)
  | missingNotice

def fullMessage := "outgoing queue full; reconnect with fresh OPENs"

def result {E : Type} (table : Nat) (fallback : E) (prior late : Option E) (queue : Offer) :
    Outcome E × List Event :=
  match prior with
  | some reason => (.refused reason, [.status table])
  | none =>
    match queue with
    | .admitted => (.sent, [.status table])
    | .closed => (.refused (late.getD fallback), [.status table,.status table])
    | .full =>
      (match late with | some reason => .refused reason | none => .missingNotice,
       [.status table,.cancel table fullMessage,.status table])

theorem canceled {E : Type} (key : Nat) (fallback : E) (first later : Option E) (v : Offer) :
    Event.cancel key fullMessage ∈ (result key fallback first later v).2 ↔
      first = none ∧ v = .full := by
  cases first <;> cases v <;> simp [result]

theorem race {E : Type} (key : Nat) (fallback late : E) :
    result key fallback none (some late) .full =
      (.refused late,[.status key,.cancel key fullMessage,.status key]) := rfl

theorem pressure (n : Nat) (extra : Nat) (sent : Bool) (over : capacity < n + extra) :
    admit false (some capacity) (n + extra) sent = .full := by
  rw [V2.Inbox.full]
  simp [Nat.not_le.mpr over]

end V2.Client.Outbox

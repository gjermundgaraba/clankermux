import V2.Detach

namespace V2.Inbox
open Detach

def budget := 4 * 1024 * 1024

def charge (width payload : Nat) := headerLen + payload + width

def reserved (available : Option Nat) (total : Nat) : Bool :=
  decide (total < 2^32) && available.any fun n => decide (total ≤ n)

def admit (closed : Bool) (available : Option Nat) (total : Nat) (posted : Bool) : Offer :=
  if closed then .closed
  else if !reserved available total then .full
  else if posted then .admitted else .closed

theorem full (available : Option Nat) (n : Nat) (sent : Bool) :
    admit false available n sent = .full ↔ ¬ (n < 2^32 ∧ ∃ free, available = some free ∧ n ≤ free) := by
  cases available <;> cases sent <;> simp [admit, reserved] <;> grind

theorem over (width n : Nat) (sent : Bool) (big : budget < charge width n) :
    admit false (some budget) (charge width n) sent = .full := by
  rw [full]
  simp [Nat.not_le.mpr big]

theorem exactFit (width n : Nat) (h : charge width n = budget) :
    admit false (some budget) (charge width n) true = .admitted := by
  rw [h]
  rfl

theorem bounded (width payload used capacity : Nat) (within : used ≤ capacity)
    (fits : admit false (some (capacity - used)) (charge width payload) true = .admitted) :
    used + charge width payload ≤ capacity := by
  simp [admit, reserved] at fits
  omega

structure Recovery where
  closing : Nat
  tail : Option ByteArray
  close : Nat
  desync : Bool

def refusedOutput (channel : Nat) (full queued : Bool) : Recovery :=
  ⟨channel, if full then some loss.compact.toByteArray else none, channel, !queued⟩

theorem localLoss (channel : Nat) (full queued : Bool) :
    let result := refusedOutput channel full queued
    result.closing = channel ∧ result.close = channel ∧
      (result.tail.isSome ↔ full) ∧ (result.desync ↔ ¬queued) := by
  cases full <;> cases queued <;> simp [refusedOutput]

end V2.Inbox

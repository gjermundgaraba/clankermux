import Gate.Funs
import V2.RegistryIds

open Aeneas Aeneas.Std Result gate registry_ids
open V2.Opening.Registry

namespace RegistryIds

inductive After : Nat → Std.U64 → Prop
  | start {next} : initial = ok next → After 0 next
  | reserve {prior current id step order} :
    After prior current → allocate current = ok id →
    observed current = ok (id, step, order) →
    After (prior + 1) (id.wrapping_add step)

theorem initialized : initial = ok 1#u64 := by rw [initial, NEXT_ID]; rfl

theorem calls (next : Std.U64) :
    allocate next = ok next ∧ observed next = ok (next, 1#u64, .Relaxed) := ⟨rfl, rfl⟩

theorem index {n next} (h : After n next) : next.val = reservation n := by
  induction h with
  | start call =>
    rw [initialized] at call
    rw [← ok_injective call]
    rfl
  | @reserve n v id step order prev read command ih =>
    rw [(calls v).2] at command
    cases ok_injective command
    rw [U64.wrapping_add_val_eq, ih]
    rw [show UScalar.size .U64 = period by simp only [UScalar.size_UScalarTyU64, U64.size, U64.numBits, UScalarTy.numBits, period], show (1#u64).val = 1 by rfl, reservation, reservation]
    rw [Nat.mod_add_mod]

theorem step {prior next} (h : After prior next) :
    allocate next = ok next ∧ next.val = reservation prior ∧
    After (prior + 1) (next.wrapping_add 1#u64) :=
  ⟨(calls next).1, index h, .reserve h (calls next).1 (calls next).2⟩

theorem total (n : Nat) : ∃ next, After n next := by
  induction n with
  | zero => exact ⟨_, .start initialized⟩
  | succ _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, (step h).2.2⟩

theorem noReuse {a b x y} (first : After a x) (later : After b y)
    (ordered : a < b) (window : b < a + period) : x ≠ y := by
  intro eq
  exact distinct a b ordered window (by rw [← index first, ← index later, eq])

theorem rollover :
    ∃ a b, After (period - 1) a ∧ After period b ∧
      allocate a = ok 0#u64 ∧ allocate b = ok 1#u64 ∧ initial = ok b := by
  obtain ⟨a, h⟩ := total (period - 1)
  obtain ⟨b, j⟩ := total period
  have x : a = 0#u64 := UScalar.eq_of_val_eq ((index h).trans wrap.2.2.1)
  have y : b = 1#u64 := UScalar.eq_of_val_eq ((index j).trans wrap.2.2.2)
  exact ⟨a, b, h, j, x ▸ (calls _).1, y ▸ (calls _).1, y.symm ▸ initialized⟩
end RegistryIds

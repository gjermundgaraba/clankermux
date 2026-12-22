import Order.Funs
import PagesCopies
import V2.Summary

open Aeneas Aeneas.Std Result order

namespace OrderSlot

abbrev Row := entry.proto.message.Session

structure Saved (s : Slot) (handle : Std.U64) (n high : Nat) (prior : Row) : Prop where
  shared : s.shared = handle
  count : s.published.val = n
  bound : n ≤ high
  pending : n < high → ∃ h : Std.U64, h.val = high ∧ s.floor = some (h, prior)
  clear : n = high → s.floor = none

theorem initial (handle : Std.U64) (prior : Row) :
    ∃ s, Slot.new handle = ok s ∧ Saved s handle 0 0 prior :=
  ⟨⟨handle, 0#u64, none⟩, rfl, rfl, rfl, Nat.le_refl _, by simp, fun _ => rfl⟩

theorem page {s handle n high prior} (saved : Saved s handle n high prior)
    (issued : Std.U64) (row : Row) (advance : high ≤ issued.val) :
    ∃ t, s.observe issued row = ok t ∧ Saved t handle n issued.val row := by
  have bound := Nat.le_trans saved.bound advance
  unfold Slot.observe
  split
  · rename_i fresh
    have lt : n < issued.val := saved.count ▸ (show s.published.val < issued.val from fresh)
    rw [proto.message.Session.Insts.CoreCloneClone.clone, Pages.sessionCopy, bind_ok]
    exact ⟨{s with floor := some (issued, row)}, rfl, saved.shared, saved.count, bound, fun _ => ⟨issued, rfl, rfl⟩,
      fun h => False.elim (Nat.ne_of_lt lt h)⟩
  · rename_i exhausted
    have le : issued.val ≤ n := saved.count ▸ Nat.le_of_not_gt exhausted
    exact ⟨s, rfl, saved.shared, saved.count, bound, fun h => False.elim (Nat.not_lt_of_ge le h),
      fun _ => saved.clear (Nat.le_antisymm saved.bound (Nat.le_trans advance le))⟩

private theorem increment (x : Std.U64) (room : x.val < Std.U64.max) :
    ∃ y, U64.checked_add x 1#u64 = some y ∧ y.val = x.val + 1 := by
  change ∃ y, Option.ofResult (UScalar.tryMk .U64 (x.val + 1)) = some y ∧ _
  have fits : x.val + 1 < 18446744073709551616 := by scalar_tac
  simp [UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, fits, Option.ofResult, UScalar.ofNatCore_val_eq]

theorem substitute {s handle n high prior} (saved : Saved s handle n high prior)
    (position : Std.U64) (row : Row) (due : position.val ≤ high) (pending : n < high) :
    ∃ t, s.select position row = ok (t, prior) ∧ Saved t handle (n+1) high prior := by
  obtain ⟨h, number, floor⟩ := saved.pending pending
  have fit : h.val ≤ Std.U64.max := by scalar_tac
  have room : s.published.val < Std.U64.max := by have := saved.count; omega
  obtain ⟨y, add, value⟩ := increment s.published room
  rw [saved.count] at value
  have earlier : position.val ≤ h.val := by omega
  simp [Slot.select, add, lift, bind_ok, core.option.Option.expect, Result.ofOption,
    core.option.Option.take, floor, earlier]
  by_cases equal : y = h
  · rw [ite_eq_left equal]
    exact ⟨⟨s.shared, y, none⟩, rfl, saved.shared, value, pending, fun hlt => False.elim (by subst y; omega), fun _ => rfl⟩
  · rw [ite_eq_right equal, proto.message.Session.Insts.CoreCloneClone.clone, Pages.sessionCopy, bind_ok]
    exact ⟨⟨s.shared, y, some (h, prior)⟩, rfl, saved.shared, value, pending, fun _ => ⟨h, number, rfl⟩,
      fun eq => False.elim (equal (UScalar.eq_of_val_eq (by omega)))⟩

theorem advance {s handle n high prior} (saved : Saved s handle n high prior)
    (position : Std.U64) (row : Row) (later : high < position.val) :
    ∃ t, s.select position row = ok (t, row) ∧ Saved t handle (n+1) position.val row := by
  have room : s.published.val < Std.U64.max := by
    have fit : position.val ≤ Std.U64.max := by scalar_tac
    have := saved.count
    have := saved.bound
    omega
  obtain ⟨y, add, value⟩ := increment s.published room
  rw [saved.count] at value
  have empty : Saved ⟨s.shared, y, none⟩ handle (n+1) (n+1) row :=
    ⟨saved.shared, value, Nat.le_refl _, by simp, fun _ => rfl⟩
  obtain ⟨t, observed, next⟩ := page empty position row (Nat.lt_of_le_of_lt saved.bound later)
  refine ⟨t, ?_, next⟩
  simp only [Slot.select, add, lift, bind_ok, core.option.Option.expect, Result.ofOption,
    core.option.Option.take]
  rcases Nat.eq_or_lt_of_le saved.bound with eq | lt
  · rw [saved.clear eq]; exact (by simp [observed])
  · obtain ⟨h, number, floor⟩ := saved.pending lt
    have ahead : ¬ position.val ≤ h.val := by omega
    simp [floor, ahead, observed]

end OrderSlot

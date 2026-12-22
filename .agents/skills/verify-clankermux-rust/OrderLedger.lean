import V2.Summary

namespace OrderLedger

abbrev Batches := List (List Nat)

def Ledger (issued : Nat) (batches : Batches) (used : List Nat) :=
  (batches.flatten ++ used).Perm (List.range' 1 issued)

theorem empty : Ledger 0 [] [] := List.Perm.refl []

theorem grant {issued pending used} (ledger : Ledger issued pending used) (count : Nat) :
    Ledger (issued + count) (List.range' (issued + 1) count :: pending) used := by
  unfold Ledger
  rw [List.flatten_cons, List.append_assoc]
  apply List.Perm.trans List.perm_append_comm
  have append := ledger.append_right (List.range' (issued + 1) count)
  have extend := List.range'_append (s := 1) (m := issued) (n := count) (step := 1)
  rw [Nat.one_mul, Nat.add_comm 1 issued] at extend
  rwa [extend] at append

theorem pop {issued left right i tail used}
    (ledger : Ledger issued (left ++ (i :: tail) :: right) used) :
    Ledger issued (left ++ tail :: right) (i :: used) ∧ 1 ≤ i ∧ i ≤ issued ∧ i ∉ used := by
  unfold Ledger at *
  simp only [List.flatten_append, List.flatten_cons, List.cons_append, List.append_assoc] at *
  have first := List.perm_middle (a := i) (l₁ := left.flatten)
    (l₂ := tail ++ (right.flatten ++ used))
  have rest := first.symm.trans ledger
  have last := List.perm_middle (a := i) (l₁ := left.flatten ++ tail ++ right.flatten) (l₂ := used)
  simp only [List.append_assoc] at last
  have bounds := List.mem_range'_1.mp (rest.subset (List.mem_cons_self ..))
  have distinct := rest.nodup_iff.mpr (List.nodup_range' 1)
  have fresh := (List.nodup_cons.mp distinct).1
  exact ⟨last.trans rest, bounds.1, by omega, fun h => fresh (by simp [h])⟩

def Within (used : List Nat) (high : Nat) := used ⊆ List.range' 1 high

theorem raised {used high next} (tracked : Within used high) (increase : high ≤ next) :
    Within used next := by
  intro i member
  have := List.mem_range'_1.mp (tracked member)
  exact List.mem_range'_1.mpr (by omega)

theorem track {used high i} (tracked : Within used high) (positive : 1 ≤ i) :
    Within (i :: used) (max high i) := by
  intro j member
  rcases List.mem_cons.mp member with eq | h
  · exact List.mem_range'_1.mpr (by omega)
  · exact raised tracked (Nat.le_max_left _ _) h

theorem clearance {issued pending used high i} (consumed : Ledger issued pending (i :: used))
    (tracked : Within used high) (positive : 1 ≤ i) (older : i ≤ high) : used.length < high := by
  have nd := consumed.nodup_iff.mpr (List.nodup_range' 1)
  have distinct := (List.nodup_append.mp nd).2.1
  have subset := track tracked positive
  rw [Nat.max_eq_left older] at subset
  simpa [Nat.lt_iff_add_one_le] using distinct.length_le_of_subset subset

end OrderLedger

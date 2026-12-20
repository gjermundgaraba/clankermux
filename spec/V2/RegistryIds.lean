namespace V2.Opening.Registry

def period : Nat := 2 ^ 64

def reservation (prior : Nat) : Nat := (prior + 1) % period

theorem distinct (earlier later : Nat)
    (ordered : earlier < later) (close : later < earlier + period) :
    reservation earlier ≠ reservation later := by
  intro same
  generalize ha : (earlier + 1) / period = a
  generalize hb : (later + 1) / period = b
  have ea := Nat.mod_add_div (earlier + 1) period
  have eb := Nat.mod_add_div (later + 1) period
  rw [ha] at ea
  rw [hb] at eb
  unfold reservation at same
  unfold period at *
  simp only [show (2 : Nat)^64 = 18446744073709551616 by decide] at *
  omega

theorem unique (a b : Nat) (one : a < period) (two : b < period)
    (eq : reservation a = reservation b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | same | gt
  · exact False.elim (distinct a b lt (by omega) eq)
  · exact same
  · exact False.elim (distinct b a gt (by omega) eq.symm)

theorem live (kept : List Nat) (next : Nat) (window : ∀ i ∈ kept, i < next ∧ next < i + period) :
    reservation next ∉ kept.map reservation := by
  intro collision
  obtain ⟨i, mem, eq⟩ := List.mem_map.mp collision
  exact distinct i next (window i mem).1 (window i mem).2 eq

theorem wrap :
    reservation 0 = 1 ∧ reservation (period - 2) = period - 1 ∧
    reservation (period - 1) = 0 ∧ reservation period = 1 := by decide

end V2.Opening.Registry

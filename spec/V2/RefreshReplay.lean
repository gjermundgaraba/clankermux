import V2.RefreshTrace

namespace V2.Refresh

theorem prefixApplied (xs : List Change) (c : Cursor)
    (consecutive : xs.map Change.seq = List.range' (c.seq + 1) xs.length) (n : Nat)
    (within : n ≤ xs.length) :
    (xs.take n).foldl advance c = ⟨c.epoch, c.seq + n⟩ := by
  induction xs generalizing c n with
  | nil =>
    simp at within
    simp [within]
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp [List.range'] at consecutive
      simp only [List.take_succ_cons, List.foldl_cons]
      have t : xs.map Change.seq = List.range' ((advance c x).seq + 1) xs.length := by
        simp [advance, consecutive]
      rw [ih _ t _ (by simpa using within)]
      simp [advance, consecutive, Nat.add_assoc, Nat.add_comm 1 n]

open Publication

theorem appliedPrefix (inputs : List ((String → Bool) × Publication.Event)) (c : Cursor)
    (n : Nat) (bound : c.seq + n ≤ (publications 0 inputs).length) :
    let replay := (publications 0 inputs).drop c.seq
    ((replay.take n).map change).foldl advance c = ⟨c.epoch, c.seq + n⟩ := by
  intro replay
  rw [List.map_take]
  apply prefixApplied
  · rw [List.map_map]
    change (replay.map Numbered.seq) = _
    simp [replay, List.map_drop, (Publication.ordered 0 inputs).2, List.drop_range', Nat.add_comm]
  · simp [replay]
    omega

theorem afterDelay (inputs : List ((String → Bool) × Publication.Event)) (c : Cursor)
    (n : Nat) (size : Numbered → Nat) (events maxFrame : Nat)
    (later : List Numbered) (arriving : List Numbered)
    (bound : c.seq + n ≤ (publications 0 inputs).length)
    (retained : Journal.fits size events maxFrame ((publications 0 inputs).drop c.seq)) :
    let history := publications 0 inputs
    let updated := history ++ later
    let request := Journal.subscribe (Journal.cut size events maxFrame history) c.epoch false
      (some c.seq) (some c.epoch)
    let processed := (request.replay history).take n
    let cursor := (processed.map change).foldl advance c
    let decision := Journal.subscribe (Journal.cut size events maxFrame updated) c.epoch false
      (some cursor.seq) (some cursor.epoch)
    if Journal.fits size events maxFrame (updated.drop cursor.seq) then
      decision = .resume cursor.seq ∧
      processed ++ (decision.replay updated ++ arriving) = ((history ++ later) ++ arriving).drop c.seq
    else decision = .gap := by
  intro history updated request processed cursor decision
  have resumed : request = .resume c.seq :=
    (Journal.continuous _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, by unfold history; omega, retained⟩
  have suffix : request.replay history = history.drop c.seq := by
    rw [resumed]; rfl
  have last : cursor = ⟨c.epoch, c.seq + n⟩ := by
    unfold cursor processed
    rw [suffix]
    exact appliedPrefix _ _ _ bound
  have past : c.seq + n ≤ updated.length := by
    simp [updated, history]
    omega
  unfold decision
  rw [last]
  simp only
  split
  next retained =>
    refine ⟨(Journal.continuous _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, past, retained⟩, ?_⟩
    rw [Journal.replayBeforeLive _ _ _ _ _ _ _ past retained]
    have eq : (updated ++ arriving).drop c.seq = history.drop c.seq ++ (later ++ arriving) := by
      rw [show updated = history ++ later from rfl, List.append_assoc, List.drop_append_of_le_length (by unfold history; omega)]
    change processed ++ (updated ++ arriving).drop _ = (updated ++ arriving).drop _
    rw [← List.drop_drop, eq]
    unfold processed
    rw [suffix]
    have small : n ≤ (history.drop c.seq).length := by
      simp [history]
      omega
    rw [List.drop_append_of_le_length small,← List.append_assoc, List.take_append_drop]
  next expired =>
    have lost := mt ((Journal.longest size events maxFrame updated).2 (c.seq + n)).mpr expired
    simp [Journal.subscribe, Journal.cut, Nat.not_lt.mpr past, Nat.lt_of_not_ge lost]

end V2.Refresh

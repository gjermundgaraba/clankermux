import V2.Read

namespace V2.Read

def beginLine (wrap : Nat → Option Bool) : Nat → Option Nat
  | 0 => some 0
  | i+1 => do
    if ← wrap (i+1) then beginLine wrap i else some (i+1)

def earlier (wrap : Nat → Option Bool) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | i+1, 0 => some (i+1)
  | i+1, n+1 => do
    if ← wrap i then earlier wrap i (n+1) else earlier wrap i n

def historyStart (top : Option Nat) (wrap : Nat → Option Bool) (lines : Nat) : Option Nat := do
  let first ← beginLine wrap (← top)
  earlier wrap first lines

abbrev Head (wrap : Nat → Option Bool) (i : Nat) : Prop :=
  i = 0 ∨ wrap i = some false

def linesBefore (wrap : Nat → Option Bool) (i : Nat) : Nat :=
  (List.range i).countP fun j => decide (Head wrap j)

private theorem firstHead {wrap top first} (found : beginLine wrap top = some first) :
    first ≤ top ∧ Head wrap first ∧ ∀ j, first < j → j ≤ top → wrap j = some true := by
  induction top with
  | zero =>
    simp [beginLine] at found
    subst first
    exact ⟨Nat.le_refl _,Or.inl rfl,by intros;omega⟩
  | succ top ih =>
    cases here : wrap (top+1) with
    | none => simp [beginLine,here] at found
    | some answer =>
      cases answer with
      | false =>
        simp [beginLine,here] at found
        subst first
        exact ⟨Nat.le_refl _,Or.inr here,by intros;omega⟩
      | true =>
        simp [beginLine,here] at found
        obtain ⟨le,head,prior⟩ := ih found
        refine ⟨by omega,head,?_⟩
        intro j lower upper
        by_cases final : j = top + 1
        · exact final ▸ here
        · exact prior j lower (by omega)

private theorem countLines {wrap first n row} (start : n = 0 → Head wrap first)
    (found : earlier wrap first n = some row) :
    row ≤ first ∧ Head wrap row ∧
      linesBefore wrap first = linesBefore wrap row + min n (linesBefore wrap first) ∧
      ∀ i, row ≤ i → i < first → (wrap i).isSome := by
  induction first generalizing n with
  | zero =>
    simp [earlier] at found
    subst row
    simp [Head,linesBefore]
  | succ first ih =>
    cases n with
    | zero =>
      simp [earlier] at found
      subst row
      exact ⟨Nat.le_refl _,start rfl,by simp,by intros;omega⟩
    | succ n =>
      cases here : wrap first with
      | none => simp [earlier,here] at found
      | some more =>
        have called : earlier wrap first (if more then n+1 else n) = some row := by
          cases more <;> simpa [earlier,here] using found
        have bound : (if more then n+1 else n) = 0 → Head wrap first := by
          cases more
          · exact fun _ => Or.inr here
          · simp
        have ⟨le,head,count,known⟩ := ih bound called
        refine ⟨by omega,head,?_,?_⟩
        · cases first with
          | zero =>
            rw [Nat.le_zero.mp le]
            simp [linesBefore,Head]
          | succ i =>
            have split : linesBefore wrap (i+1+1) =
                linesBefore wrap (i+1) + if more then 0 else 1 := by
              rw [linesBefore,List.range_succ]
              cases more <;> simp [linesBefore,Head,here]
            cases more <;> simp only [Bool.false_eq_true, ↓reduceIte] at count split <;> omega
        · intro i lower upper
          by_cases last : i = first
          · simp [last,here]
          · exact known i lower (by omega)

theorem logicalLinesSelected {wrap top n row} (read : historyStart (some top) wrap n = some row) :
    ∃ first, row ≤ first ∧ first ≤ top ∧ Head wrap row ∧ Head wrap first ∧
      (∀ i, first < i → i ≤ top → wrap i = some true) ∧
      (∀ i, row ≤ i → i < first → (wrap i).isSome) ∧
      linesBefore wrap first = linesBefore wrap row + min n (linesBefore wrap first) := by
  obtain ⟨first,beginning,found⟩ := Option.bind_eq_some_iff.mp
    (show (beginLine wrap top).bind (fun first => earlier wrap first n) = some row from read)
  have ⟨upper,head,joined⟩ := firstHead beginning
  have ⟨lower,valid,count,known⟩ := countLines (fun _ => head) found
  exact ⟨first,lower,upper,valid,head,joined,known,count⟩

theorem wraps :
    let start := historyStart (some 7) fun i => some (i ∈ [2, 4, 5, 7])
    let lost := fun i => some (i == 0)
    historyStart (some 2) lost 1 = some 1 ∧ historyStart (some 2) lost 2 = some 0 ∧
      linesBefore lost 1 = 1 ∧ start 0 = some 6 ∧ start 1 = some 3 ∧ start 2 = some 1 ∧ start 3 = some 0 ∧
      historyStart (some 7) (fun i => if i = 6 then none else some true) 0 = none ∧
      historyStart (some 7) (fun i => if i = 5 then none else some (i = 7)) 1 = none := by
  decide +kernel

end V2.Read

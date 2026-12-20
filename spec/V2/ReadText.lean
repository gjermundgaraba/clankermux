import V2.HistoryRows
import V2.Json
import V2.Lossy

namespace V2.Read

structure Text where
  text : String
  truncated : Bool
  deriving DecidableEq, Repr

structure Terminal where
  alternate : Bool
  screenTop : Option Nat
  height : Nat
  rowContinues : Nat → Option Bool
  render : Format → Nat → Option (List UInt8)

def Terminal.historyStart (t : Terminal) : Nat → Option Nat :=
  V2.Read.historyStart t.screenTop t.rowContinues

def observe {α} : Option α → Except ErrorCode α
  | some a => .ok a
  | none => .error .internal

def firstRow (term : Terminal) : Rows → Except ErrorCode Nat
  | .screen lines => observe (term.historyStart lines)
  | .history => .ok 0
  | .alternate =>
    if term.alternate then observe term.screenTop else .error .scopeUnavailable
  | .lastCommand => .error .internal

def logicalLines : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    if c = '\n' then [c] :: logicalLines cs else
      match logicalLines cs with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

theorem rejoinLines (cs : List Char) : (logicalLines cs).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [logicalLines]
    split
    · simp [ih]
    · cases h : logicalLines cs <;> simp [h] at ih ⊢ <;> rw [ih]

def newestLines (s : String) (count : Nat) : String :=
  let lines := logicalLines s.toList
  String.ofList (lines.drop (lines.length - count)).flatten

def longest {α} (fits : List α → Bool) : List α → List α
  | [] => []
  | a :: as => if fits (a :: as) then a :: as else longest fits as

theorem longestSuffix {α} (fits : List α → Bool) (empty : fits []) (xs : List α) :
    longest fits xs <:+ xs ∧ fits (longest fits xs) ∧
    ∀ ys, ys <:+ xs → fits ys → ys <:+ longest fits xs := by
  induction xs with
  | nil => exact ⟨List.suffix_refl _, empty, fun _ h _ => h⟩
  | cons x xs ih =>
    rw [longest]
    split
    · exact ⟨List.suffix_refl _, by assumption, fun _ h _ => h⟩
    · refine ⟨ih.1.trans (List.suffix_cons _ _), ih.2.1, ?_⟩
      intro ys h hf
      rcases List.suffix_cons_iff.mp h with rfl | h
      · contradiction
      exact ih.2.2 _ h hf

def fit (text : String) (budget : Nat) : Text :=
  let fits := fun cs => decide (Json.textBytes (String.ofList cs) ≤ budget)
  let lines := longest (fun ls => fits ls.flatten) (logicalLines text.toList)
  let kept := if lines.isEmpty then longest fits text.toList else lines.flatten
  ⟨String.ofList kept, decide (budget < Json.textBytes text)⟩

theorem fitSuffix (s : String) (budget : Nat) :
    (fit s budget).text.toList <:+ s.toList ∧ Json.textBytes (fit s budget).text ≤ budget := by
  let fits := fun cs => decide (Json.textBytes (String.ofList cs) ≤ budget)
  have empty : fits [] := by simp [fits, Json.textBytes]
  obtain ⟨h, hf, _⟩ := longestSuffix (fun ls => fits ls.flatten) empty (logicalLines s.toList)
  unfold fit
  dsimp only
  split
  · obtain ⟨hc, hfc, _⟩ := longestSuffix fits empty s.toList
    exact ⟨by simpa using hc, of_decide_eq_true hfc⟩
  · refine ⟨?_, of_decide_eq_true hf⟩
    rw [String.toList_ofList]
    obtain ⟨ls, he⟩ := h
    exact ⟨ls.flatten, by rw [← List.flatten_append, he, rejoinLines]⟩

def FitsLines (lines : List (List Char)) (budget : Nat) : Prop :=
  Json.textBytes (String.ofList lines.flatten) ≤ budget

theorem wholeOrScalars (s : String) (budget : Nat) :
    let lines := logicalLines s.toList
    let kept := (fit s budget).text.toList
    (∃ ls, ls <:+ lines ∧ ls ≠ [] ∧ kept = ls.flatten ∧
      ∀ ys, ys <:+ lines → FitsLines ys budget → ys <:+ ls) ∨
    ((∀ ys, ys <:+ lines → FitsLines ys budget → ys = []) ∧
      ∀ cs, cs <:+ s.toList → Json.textBytes (String.ofList cs) ≤ budget → cs <:+ kept) := by
  let fits := fun cs => decide (Json.textBytes (String.ofList cs) ≤ budget)
  have empty : fits [] := by simp [fits, Json.textBytes]
  obtain ⟨h, _, best⟩ := longestSuffix (fun ls => fits ls.flatten) empty (logicalLines s.toList)
  unfold fit
  dsimp only
  rw [String.toList_ofList]
  split
  · rename_i none
    refine Or.inr ⟨fun ys suffix bounded => ?_, fun cs suffix bounded =>
      (longestSuffix fits empty s.toList).2.2 cs suffix (decide_eq_true bounded)⟩
    have sub := best ys suffix (decide_eq_true bounded)
    rw [List.isEmpty_iff.mp none] at sub
    simpa using sub
  · rename_i some
    exact Or.inl ⟨_, h, fun he => some (List.isEmpty_iff.mpr he), rfl, fun ys suffix bounded =>
      best ys suffix (decide_eq_true bounded)⟩

theorem noCut (s : String) (budget : Nat) (h : Json.textBytes s ≤ budget) :
    fit s budget = ⟨s, false⟩ := by
  let fits := fun cs => decide (Json.textBytes (String.ofList cs) ≤ budget)
  have exactFit {α} (f : List α → Bool) (xs : List α) (hf : f xs) :
      longest f xs = xs := by cases xs <;> simp [longest, hf]
  have hc : fits s.toList := by simp [fits, h]
  have hl := exactFit (fun ls => fits ls.flatten) (logicalLines s.toList)
    (by simpa [rejoinLines] using hc)
  unfold fit
  dsimp only
  rw [hl, exactFit _ _ hc, rejoinLines]
  simp [Nat.not_lt.mpr h]

def terminateLine (s : String) : String :=
  if s.isEmpty || s.toList.getLast? == some '\n' then s else s.push '\n'

def plain (term : Terminal) (rows : Rows) (start : Nat) : Except ErrorCode String := do
  let render := fun row => observe ((term.render .text row).map lossy)
  if let .screen (n+1) := rows then
    if start > 0 then
      let top ← observe (term.historyStart 0)
      if (← render top).isEmpty then return newestLines (← render 0) (n+1)
  render start

def probeRow (width probe low high budget oversized fitting : Nat) : Nat :=
  let span := high - low
  let guess := if probe < 3 then min width ((oversized - budget) * span) / (oversized - fitting)
    else span / 2
  low + max 1 (min (span - 1) guess)

theorem interior (width probe low high budget oversized fitting : Nat) (h : low + 1 < high) :
    low < probeRow width probe low high budget oversized fitting ∧
    probeRow width probe low high budget oversized fitting < high := by
  unfold probeRow
  dsimp only
  omega

def laterRow (render : Nat → Option String) (budget probe low high oversized : Nat)
    (best : String) : Option String :=
  if low + 1 < high then
    let mid := probeRow (2^64-1) probe low high budget oversized (Json.textBytes best)
    match render mid with
    | none => none
    | some candidate =>
      if Json.textBytes candidate ≤ budget then
        laterRow render budget (probe + 1) low mid oversized candidate
      else laterRow render budget (probe + 1) mid high (Json.textBytes candidate) best
  else some best
termination_by high - low
decreasing_by
  all_goals have := interior (2^64-1) probe low high budget oversized (Json.textBytes best) (by omega)
            omega

def styled (term : Terminal) (format : Format) (start budget : Nat) : Except ErrorCode Text := do
  let render := fun row => (term.render format row).map lossy
  let s ← observe (render start)
  if Json.textBytes s ≤ budget then return ⟨s, false⟩
  let top ← observe term.screenTop
  let stop := top + term.height
  if stop ≥ 2^32 then throw .internal
  return ⟨← observe (laterRow render budget 0 start stop (Json.textBytes s) ""), true⟩

def fromTerminal (term : Terminal) (rows : Rows) (format : Format) (budget : Nat) :
    Except ErrorCode Text := do
  let start ← firstRow term rows
  match format with
  | .text => return fit (terminateLine (← plain term rows start)) budget
  | _ => styled term format start budget

def Candidate (render : Nat → Option String) (stop row : Nat) (s : String) : Prop :=
  (row < stop ∧ render row = some s) ∨ (row = stop ∧ s = "")

def Oversize (render : Nat → Option String) (budget row : Nat) : Prop :=
  ∃ s, render row = some s ∧ budget < Json.textBytes s

theorem boundary {render : Nat → Option String} {budget probe low high oversized stop : Nat}
    {best result : String} (ordered : low < high)
    (left : Oversize render budget low) (right : Candidate render stop high best)
    (fits : Json.textBytes best ≤ budget)
    (run : laterRow render budget probe low high oversized best = some result) :
    Json.textBytes result ≤ budget ∧ ∃ i, low < i ∧ i ≤ high ∧
      Candidate render stop i result ∧ Oversize render budget (i - 1) := by
  unfold laterRow at run
  split at run
  · rename_i longer
    have mid := interior (2^64-1) probe low high budget oversized (Json.textBytes best) longer
    dsimp only at run
    split at run
    · contradiction
    · rename_i s h
      split at run
      · rename_i small
        have bound : high ≤ stop := by unfold Candidate at right; omega
        obtain ⟨hf, i, lt, le, kept, dropped⟩ :=
          boundary (stop := stop) mid.1 left (Or.inl ⟨by omega, h⟩) small run
        exact ⟨hf, i, lt, by omega, kept, dropped⟩
      · rename_i big
        obtain ⟨hf, i, lt, le, kept, dropped⟩ :=
          boundary mid.2 ⟨s, h, Nat.lt_of_not_ge big⟩ right fits run
        exact ⟨hf, i, by omega, le, kept, dropped⟩
  · cases run
    exact ⟨fits, high, ordered, Nat.le_refl _, right, by rwa [show high - 1 = low by omega]⟩
termination_by high - low
decreasing_by all_goals omega

theorem styledBound {t : Terminal} {format : Format} {start budget : Nat} {r : Text}
    (h : styled t format start budget = .ok r) : Json.textBytes r.text ≤ budget := by
  let render := fun row => (t.render format row).map lossy
  unfold styled at h
  cases first : render start with
  | none =>
    unfold render at first
    simp [first, observe, bind, Except.bind] at h
  | some s =>
    unfold render at first
    simp [first, observe, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
      assumption
    rename_i large
    cases top : t.screenTop with
    | none => simp [top] at h
    | some n =>
      simp [top] at h
      split at h
      · contradiction
      cases run : laterRow render budget 0 start (n + t.height) (Json.textBytes s) "" with
      | none =>
        unfold render at run
        simp [run] at h
      | some out =>
        unfold render at run
        simp [run] at h
        subst r
        by_cases ordered : start < n + t.height
        · exact (boundary ordered ⟨s, first, Nat.lt_of_not_ge large⟩ (Or.inr ⟨rfl, rfl⟩)
            (by simp [Json.textBytes]) run).1
        · rw [laterRow, ite_eq_right (by omega)] at run
          cases run
          simp [Json.textBytes]

theorem bounded {t : Terminal} {rows : Rows} {format : Format} {budget : Nat} {r : Text}
    (h : fromTerminal t rows format budget = .ok r) : Json.textBytes r.text ≤ budget := by
  unfold fromTerminal at h
  cases hrow : firstRow t rows <;> simp only [bind, Except.bind, hrow, pure, Except.pure] at h
  · contradiction
  cases format with
  | text =>
    dsimp only at h
    split at h
    · contradiction
    · cases h
      exact (fitSuffix _ _).2
  | _ => exact styledBound h

theorem examples :
    newestLines "A\nB\nC\n" 2 = "B\nC\n" ∧
    fit "A\nB\nC\n" 5 = ⟨"C\n", true⟩ ∧
    fit "Aé\n" 4 = ⟨"é\n", true⟩ ∧ fit "Aé\n" 3 = ⟨"\n", true⟩ ∧
    fit "Aé\n" 1 = ⟨"", true⟩ := by
  decide +kernel

end V2.Read

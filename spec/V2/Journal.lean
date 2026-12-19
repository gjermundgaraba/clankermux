namespace V2.Journal

variable {α : Type} (size : α → Nat) (events maxFrame : Nat)

def fits (xs : List α) : Bool :=
  decide (xs.length ≤ events ∧ (xs.map size).sum ≤ 2 * maxFrame)

def lost : List α → Nat
  | [] => 0
  | x :: xs =>
    if fits size events maxFrame (x :: xs) then 0 else lost xs + 1

theorem longest (xs : List α) :
    lost size events maxFrame xs ≤ xs.length ∧
    ∀ k, fits size events maxFrame (xs.drop k) ↔ lost size events maxFrame xs ≤ k := by
  induction xs with
  | nil => simp [lost, fits]
  | cons x xs ih =>
    rw [lost]
    split
    next full =>
      refine ⟨Nat.zero_le _, fun k => iff_of_true ?_ (Nat.zero_le _)⟩
      simp only [fits, decide_eq_true_eq] at full ⊢
      rw [List.length_drop, List.map_drop]
      have := congrArg List.sum (List.take_append_drop k ((x :: xs).map size))
      rw [List.sum_append] at this
      constructor <;> omega
    next over =>
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      intro k
      cases k with
      | zero => simp [over]
      | succ k => simpa using ih.2 k

structure Cut where
  oldest : Nat
  latest : Nat
  deriving DecidableEq

def cut (xs : List α) : Cut := ⟨lost size events maxFrame xs + 1, xs.length⟩

theorem emptySuffix (xs : List α) :
    let c := cut size events maxFrame xs
    c.oldest = c.latest + 1 ↔ xs.drop (c.oldest - 1) = [] := by
  have := (longest size events maxFrame xs).1
  simp [cut, List.drop_eq_nil_iff]
  omega

inductive Decision where
  | invalidRequest
  | page
  | gap
  | resume (after : Nat)
  deriving DecidableEq

def subscribe (c : Cut) (current : String) (active : Bool) :
    Option Nat → Option String → Decision
  | none, none => .page
  | some after, some previous =>
    if active then .invalidRequest
    else if previous ≠ current then .gap
    else if c.latest < after then .invalidRequest
    else if after < c.oldest - 1 then .gap
    else .resume after
  | _, _ => .invalidRequest

def Decision.replay (xs : List α) : Decision → List α
  | .resume after => xs.drop after
  | _ => []

def Decision.install (active : Bool) (complete : Bool) : Decision → Bool
  | .invalidRequest => false
  | _ => !active && complete

theorem continuous (xs : List α) (current previous : String) (active : Bool) (after : Nat) :
    subscribe (cut size events maxFrame xs) current active (some after) (some previous) =
        .resume after ↔
      active = false ∧ previous = current ∧ after ≤ xs.length ∧
        fits size events maxFrame (xs.drop after) := by
  rw [(longest size events maxFrame xs).2]
  simp [subscribe, cut]
  cases active <;> by_cases same : previous = current <;> simp [same]
  by_cases past : xs.length < after
  · simp [past, Nat.not_le.mpr past]
  by_cases stale : after < lost size events maxFrame xs
  · simp [past, stale, Nat.not_le.mpr stale]
  simp [past, stale, Nat.le_of_not_gt past, Nat.le_of_not_gt stale]

theorem replayBeforeLive (xs later : List α) (current : String) (after : Nat)
    (past : after ≤ xs.length) (retained : fits size events maxFrame (xs.drop after)) :
    let d := subscribe (cut size events maxFrame xs) current false (some after) (some current)
    d.replay xs ++ later = (xs ++ later).drop after := by
  rw [List.drop_append_of_le_length past]
  have := (continuous size events maxFrame xs current current false after).mpr
    ⟨rfl, rfl, past, retained⟩
  simp [this, Decision.replay]

theorem restart (c : Cut) {current previous : String} (fresh : previous ≠ current) (after : Nat) :
    subscribe c current false (some after) (some previous) = .gap := by
  simp [subscribe, fresh]

theorem once (c : Cut) (current : String) (after : Option Nat) (previous : Option String) :
    let d := subscribe c current true after previous
    d = (if after = none ∧ previous = none then .page else .invalidRequest) ∧
      d.install true true = false := by
  cases after <;> cases previous <;> simp [subscribe, Decision.install]

theorem boundaries :
    let xs := [2, 2, 4, 3]
    let c := cut id 3 4 xs
    let ask := subscribe c "live" false
    c = ⟨3, 4⟩ ∧ cut id 3 4 [2, 2, 4] = ⟨1, 3⟩ ∧ cut id 0 4 xs = ⟨5, 4⟩ ∧
    ask none none = .page ∧ ask none (some "live") = .invalidRequest ∧
    ask (some 1) none = .invalidRequest ∧ ask (some 1) (some "live") = .gap ∧
    (ask (some 2) (some "live")).replay xs = [4, 3] ∧
    ask (some 4) (some "live") = .resume 4 ∧
    ask (some 5) (some "live") = .invalidRequest ∧
    ask (some 5) (some "old") = .gap := by
  decide

end V2.Journal

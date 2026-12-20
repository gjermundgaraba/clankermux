import V2.Command

namespace V2.Command

inductive Kind where
  | primary | right | continuation | secondary
  deriving DecidableEq, Repr

inductive Mark where
  | prompt (kind : Kind)
  | input
  | output
  | finish (exit : Option Int)
  deriving DecidableEq, Repr

def Within (limit : Nat) (xs : List Command) : Prop := xs.length ≤ limit

def newest (limit : Nat) (xs : List α) : List α := xs.drop (xs.length - limit)

def apply (limit : Nat) (xs : List Command) (atByte : Nat) (mark : Mark) :
    Bool × List Command :=
  match mark, xs.getLast? with
  | .prompt .primary, some { output := none, «end» := none, .. } => (false, xs)
  | .prompt .primary, previous =>
    let base := if previous.any (·.output.isNone) then xs.dropLast else xs
    (true, newest limit (base ++ [⟨atByte, none, none, none⟩]))
  | .output, some (c@{ output := none, «end» := none, .. }) =>
    (true, xs.dropLast ++ [{ c with output := some atByte }])
  | .output, _ => (true, newest limit (xs ++ [⟨atByte, some atByte, none, none⟩]))
  | .finish exit, some (c@{ «end» := none, .. }) =>
    (true, xs.dropLast ++ [{ c with «end» := some atByte, exit }])
  | _, _ => (false, xs)

theorem applyCeiling (limit : Nat) (xs : List Command) (atByte : Nat) (mark : Mark)
    {ceiling : Nat} (cap : limit ≤ ceiling) (bound : xs.length ≤ ceiling) :
    (apply limit xs atByte mark).2.length ≤ ceiling := by
  unfold apply
  split <;> simp [newest] <;> grind

theorem appliesWithin (limit : Nat) (xs : List Command) (atByte : Nat) (mark : Mark)
    (bound : Within limit xs) : Within limit (apply limit xs atByte mark).2 :=
  applyCeiling limit xs atByte mark (Nat.le_refl _) bound

theorem stable (limit : Nat) (xs : List Command) (atByte : Nat) (mark : Mark)
    (h : (apply limit xs atByte mark).1 = false) : (apply limit xs atByte mark).2 = xs := by
  unfold apply at *
  split <;> simp_all

inductive Event where
  | started (offset : Nat)
  | ended (offset : Nat) (exit : Option Int)
  deriving DecidableEq, Repr

def events (offset : Nat) : Mark → List Event
  | .output => [.started offset]
  | .finish exit => [.ended offset exit]
  | _ => []

def promptOffsets (marks : List (Nat × Mark)) : List Nat :=
  marks.filterMap fun (offset, mark) => if mark == .prompt .primary then some offset else none

namespace Observed

def prompt (retained : Nat) (xs : List Nat) (offset : Nat) : List Nat :=
  newest 1024 (xs.filter (· ≥ retained) ++ [offset])

structure Batch where
  commands : List Command
  prompts : List Nat
  emitted : List Event
  changed : Bool
  deriving DecidableEq, Repr

def turn (limit retained : Nat) (s : Batch) (m : Nat × Mark) : Batch :=
  let (offset, mark) := m
  let commands := (apply limit s.commands offset mark).2
  { commands
    prompts := if mark == .prompt .primary then prompt retained s.prompts offset else s.prompts
    emitted := s.emitted ++ events offset mark
    changed := s.changed || decide (current commands ≠ current s.commands) }

def flush (limit retained : Nat) (s : Batch) (marks : List (Nat × Mark)) : Batch :=
  marks.foldl (turn limit retained) s

theorem flushCeiling (limit retained : Nat) (s : Batch) (marks : List (Nat × Mark))
    {ceiling : Nat} (cap : limit ≤ ceiling) (hc : s.commands.length ≤ ceiling)
    (hp : s.prompts.length ≤ 1024) :
    (flush limit retained s marks).commands.length ≤ ceiling ∧
    (flush limit retained s marks).prompts.length ≤ 1024 := by
  induction marks generalizing s with
  | nil => exact ⟨hc, hp⟩
  | cons m ms ih =>
    apply ih
    · exact applyCeiling _ _ _ _ cap hc
    · simp [turn, prompt, newest]; split <;> simp_all <;> omega

theorem bounded (limit retained : Nat) (s : Batch) (marks : List (Nat × Mark))
    (hc : s.commands.length ≤ limit) (hp : s.prompts.length ≤ 1024) :
    (flush limit retained s marks).commands.length ≤ limit ∧
    (flush limit retained s marks).prompts.length ≤ 1024 :=
  flushCeiling limit retained s marks (Nat.le_refl _) hc hp

theorem ordered (limit retained : Nat) (s : Batch) (marks : List (Nat × Mark)) :
    (flush limit retained s marks).emitted =
      s.emitted ++ marks.flatMap (fun m => events m.1 m.2) ∧
    (flush limit retained s marks).prompts =
      (promptOffsets marks).foldl (prompt retained) s.prompts := by
  induction marks generalizing s with
  | nil => simp [flush, promptOffsets]
  | cons m ms ih =>
    rw [show flush limit retained s (m :: ms) = flush limit retained (turn limit retained s m) ms from rfl,
      (ih _).1, (ih _).2]
    simp [turn, promptOffsets]
    grind

def announce (before : Option Command) (s : Batch) : Bool :=
  s.changed && decide (current s.commands ≠ before)

theorem coalesced (limit retained : Nat) (s : Batch) (marks : List (Nat × Mark)) :
    announce (current s.commands) (flush limit retained s marks) =
    decide (current (flush limit retained s marks).commands ≠ current s.commands) := by
  suffices (flush limit retained s marks).changed = false →
      s.changed = false ∧ current (flush limit retained s marks).commands = current s.commands by
    unfold announce
    cases h : (flush limit retained s marks).changed <;> simp_all
  induction marks generalizing s with
  | nil => simp [flush]
  | cons m ms ih =>
    intro h
    obtain ⟨flag, last⟩ := ih (turn limit retained s m) h
    simp [turn] at flag
    exact ⟨flag.1, last.trans flag.2⟩

theorem redraw :
    let marks : List (Nat × Mark) := [(8, .prompt .primary), (16, .prompt .primary)]
    flush 1 0 ⟨[], [], [], false⟩ marks =
      ⟨[⟨8, none, none, none⟩], [8,16], [], false⟩ := by decide

theorem missedRetained :
    let prior := (List.range 1024).map fun i => (i + 1) * 8
    prior.head? = some 8 ∧ (prompt 0 prior 8200).head? = some 16 := by
  have keep (xs : List Nat) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
  simp [prompt, newest, List.head?_eq_getElem?, keep]

theorem stale :
    prompt 10 [] 8 = [8] ∧ prompt 10 [8] 16 = [16] := by decide

end Observed
end V2.Command

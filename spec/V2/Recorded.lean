import V2.Log
import V2.Tail

namespace V2

structure Recorded where
  exit : Exit
  offset : Nat
  tail : Tail.Page
  deriving DecidableEq, Repr

namespace Recorded

abbrev Selection := Except ErrorCode (Exit × Log.Window)

def filter (i : Log.FilterInput) : Tail.Ran :=
  Tail.run i.previous i.skipPartial i.bytes i.maxBytes i.budget i.final

def consumed (budget : Nat) (selection : Selection) : Nat :=
  match selection with
  | .error _ => 0
  | .ok (_, w) => (filter (w.input budget)).consumed

def render (budget : Nat) (selection : Selection) : Except ErrorCode Recorded := do
  let (exit, w) ← selection
  let tail ← Tail.record w.previous w.bytes w.startOffset w.nextOffset w.truncated budget
  return ⟨exit, w.nextOffset, tail⟩

def record (marker : Except ErrorCode Log.Completion) (file : Log.File) (after : Nat)
    (maxBytes : Option Nat) (budget : Nat) : Except ErrorCode Recorded :=
  render budget (Log.record marker file after maxBytes)

theorem complete {budget e w r}
    (result : render budget (.ok (e, w)) = .ok r) :
    r.tail.complete ∧ r.tail.nextOffset = r.offset ∧
      r.tail.text = (filter (w.input budget)).text ∧
      consumed budget (.ok (e, w)) = w.bytes.length := by
  simp [render, Tail.record, consumed, filter, Log.Window.input, Except.bind, Bind.bind] at *
  by_cases h : (Tail.run w.previous false w.bytes w.bytes.length budget true).consumed = w.bytes.length
  · simp [h, pure, Except.pure] at result
    subst r
    simp [h]
  · simp [h] at result

theorem short {budget e w} (partialWindow : consumed budget (.ok (e, w)) ≠ w.bytes.length) :
    render budget (.ok (e, w)) = .error .internal := by
  simp [consumed, filter, Log.Window.input] at partialWindow
  simp [render, Tail.record, partialWindow, Except.bind, Bind.bind]

theorem context :
    record (.ok ⟨.code 7,4,false,false⟩) (.opened 4 (some [65,13,10,255])) 1 (some 2) 4 =
      .ok ⟨.code 7,4,⟨"�",2,4,true,true⟩⟩ := by
  rfl

private theorem lengthBound {bytes after stop limit w}
    (selected : Log.window bytes after stop limit = .ok w) : w.bytes.length ≤ limit := by
  simp only [Log.window, Bind.bind, Except.bind, Pure.pure, Except.pure] at selected
  split at selected
  · contradiction
  · have := Log.interval (after := after) (stop := stop) (by omega) limit
    split at selected
    · rename_i xs read
      simp at selected
      subst w
      unfold Log.read at read
      split at read
      · simp at read
        subst xs
        simp
      · cases bytes with
        | none => contradiction
        | some bs =>
          simp only [Option.bind_some] at read
          split at read
          · simp at read
            subst xs
            simp [List.length_drop, List.length_take]
            split <;> omega
          · contradiction
    · contradiction

theorem selectedLength {marker file after maxBytes e w}
    (selected : Log.record marker file after maxBytes = .ok (e,w)) : w.bytes.length ≤ tailMaxBytes := by
  simp only [Log.record, Bind.bind, Except.bind, Pure.pure, Except.pure] at selected
  split at selected
  · contradiction
  · rename_i h
    have valid := Decidable.of_not_not h
    split at selected
    · contradiction
    · split at selected
      · split at selected
        · contradiction
        · rename_i window accepted
          simp at selected
          obtain ⟨_,rfl⟩ := selected
          exact Nat.le_trans (lengthBound accepted) valid.2
      · contradiction

theorem countBound (marker file after maxBytes budget) :
    consumed budget (Log.record marker file after maxBytes) ≤ tailMaxBytes := by
  cases h : Log.record marker file after maxBytes with
  | error _ => exact Nat.zero_le _
  | ok selected =>
    obtain ⟨e,w⟩ := selected
    exact Nat.le_trans (Tail.bounds w.previous false w.bytes w.bytes.length budget true).2.1 (selectedLength h)

end Recorded
end V2

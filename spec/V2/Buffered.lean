import V2.Tail

namespace V2.Tail.Text

def Buffered (t : V2.Tail.Text) : Prop :=
  match t.partialBytes with
  | [] => True
  | x :: xs => 194 ≤ x ∧ x ≤ 244 ∧
      xs.length + 2 ≤ (if x < 224 then 2 else if x < 240 then 3 else 4)

private theorem started (t : V2.Tail.Text) (b : UInt8) (empty : t.partialBytes = []) :
    (t.start b).Buffered := by
  unfold start
  repeat' first | split | dsimp only
  all_goals simp [Buffered,emit,empty]
  all_goals rename_i lim; exact ⟨lim.1,lim.2,by split <;> (try split) <;> omega⟩

theorem buffered (t : V2.Tail.Text) (b : UInt8) (initial : t.Buffered) :
    (t.input b).Buffered := by
  unfold Buffered at initial
  rw [input]
  cases h : t.partialBytes with
  | nil => exact started t b h
  | cons x xs =>
    simp only [h] at initial
    simp only
    split
    · exact started _ b (by simp [resolve,emit,h])
    · generalize hw : (if x < 224 then 2 else if x < 240 then 3 else 4) = n
      split
      · rename_i short
        simp [Buffered, hw, initial.1, initial.2.1]
        simp at short
        omega
      · split <;> simp [Buffered, emit]

end V2.Tail.Text

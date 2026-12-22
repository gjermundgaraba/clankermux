import V2.KeyScan

namespace V2.Client.KeyPrefix
open KeyScan

def continuation (b : BitVec 8) := 128 ≤ b.toNat ∧ b.toNat < 192
instance (b : BitVec 8) : Decidable (continuation b) := by unfold continuation; infer_instance

def seek : WireBytes → Option (BitVec 8 × Nat)
  | [] => none
  | b :: bs =>
    if continuation b then (seek bs).map (fun (x,n) => (x,n+1))
    else some (b,1)

def need (b : BitVec 8) :=
  if b.toNat < 192 then 1
  else if b.toNat < 224 then 2
  else if b.toNat < 240 then 3
  else if b.toNat < 248 then 4
  else 1

def hold (xs : WireBytes) :=
  match seek xs.reverse with
  | none => 0
  | some (b,n) => if n < need b then n else 0

theorem bounded (xs : WireBytes) : hold xs ≤ xs.length ∧ hold xs < 4 := by
  have size (ys : WireBytes) (b n) (h : seek ys = some (b,n)) : n ≤ ys.length := by
    induction ys generalizing b n with
    | nil => cases h
    | cons y ys ih =>
      rw [seek] at h
      split at h
      · cases prior : seek ys with
        | none => simp [prior] at h
        | some p =>
          obtain ⟨c,m⟩ := p
          simp [prior] at h
          have := ih c m prior
          simp;omega
      · simp at h; simp;omega
  unfold hold
  cases h : seek xs.reverse with
  | none => simp
  | some p =>
    obtain ⟨b,n⟩ := p
    have := size _ _ _ h
    simp at this
    simp only [need]
    split <;> split <;> repeat' first | omega | split

theorem widths (strings : Bool) (xs : WireBytes) (nonempty : xs ≠ []) :
    Width xs.length (scan strings xs) := by
  cases xs with
  | nil => contradiction
  | cons b tail => exact progress strings b tail

def cut (strings : Bool) (xs : WireBytes) : Nat :=
  if _empty : xs = [] then 0
  else
    match _span : scan strings xs with
    | .incomplete => 0
    | .sequence n => n + cut strings (xs.drop n)
    | .plain n =>
      let tail := hold (xs.take n)
      if tail = 0 then n + cut strings (xs.drop n) else n - tail
termination_by xs.length
decreasing_by
  all_goals
    have width := widths strings xs _empty
    rw [_span] at width
    simp only [Width] at width
    simp [List.length_drop];omega

theorem fits (strings : Bool) (xs : WireBytes) : cut strings xs ≤ xs.length := by
  rw [cut]
  split
  · omega
  · rename_i nonempty
    have width := widths strings xs nonempty
    split
    · omega
    · rename_i n read
      rw [read] at width
      simp only [Width] at width
      have := fits strings (xs.drop n)
      simp only [List.length_drop] at this
      omega
    · rename_i n read
      rw [read] at width
      simp only [Width] at width
      have := fits strings (xs.drop n)
      simp only [List.length_drop] at this
      dsimp only
      split <;> omega
termination_by xs.length
decreasing_by
  all_goals
    simp only [Width, *] at width
    simp;omega

def splitAt (strings : Bool) (xs : WireBytes) :=
  (xs.take (cut strings xs), xs.drop (cut strings xs))

theorem lossless (strings : Bool) (xs : WireBytes) :
    (splitAt strings xs).1 ++ (splitAt strings xs).2 = xs := List.take_append_drop _ _

def splitInput (flush strings : Bool) (xs : WireBytes) :=
  if flush then (xs,[]) else splitAt strings xs

def deadline (previous : Option Nat) (now : Nat) (held : WireBytes) : Option Nat :=
  if held.isEmpty then none else some (previous.getD (now + 25000000))

theorem firstWait (start later : Nat) (b c : BitVec 8) (xs ys : WireBytes) :
    let first := deadline none start (b::xs)
    first = some (start + 25000000) ∧
    deadline first later (c::ys) = first ∧
    deadline first later [] = none := by simp [deadline]

theorem flushAll (strings : Bool) (xs : WireBytes) (prev : Option Nat) (now : Nat) :
    splitInput true strings xs = (xs,[]) ∧
    deadline prev now (splitInput true strings xs).2 = none := by simp [splitInput,deadline]

end V2.Client.KeyPrefix

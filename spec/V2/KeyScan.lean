import V2.Wire

namespace V2.Client.KeyScan

inductive Span where
  | plain (n : Nat)
  | sequence (n : Nat)
  | incomplete
  deriving DecidableEq, Repr

def csi (offset : Nat) : WireBytes → Span
  | [] => .incomplete
  | b :: tail =>
    if 32 ≤ b.toNat ∧ b.toNat ≤ 63 then csi (offset + 1) tail
    else if 64 ≤ b.toNat ∧ b.toNat ≤ 126 then .sequence (offset + 1)
    else .sequence offset

def control (osc : Bool) (offset : Nat) : WireBytes → Span
  | [] => .incomplete
  | b :: tail =>
    if b.toNat = 27 then
      match tail with
      | [] => .incomplete
      | d :: _ => if d.toNat = 92 then .sequence (offset + 2) else .sequence offset
    else if osc ∧ b.toNat = 7 then .sequence (offset + 1)
    else control osc (offset + 1) tail

def escape (strings : Bool) (kind : BitVec 8) (tail : WireBytes) : Span :=
  if kind.toNat = 91 then csi 2 tail
  else if strings ∧ kind.toNat ∈ [93,80,88,94,95] then control (kind.toNat = 93) 2 tail
  else if kind.toNat = 79 then if tail.isEmpty then .incomplete else .sequence 3
  else .sequence 2

def scan (strings : Bool) : WireBytes → Span
  | [] => .plain 0
  | b :: tail =>
    if b.toNat = 27 then
      match tail with
      | [] => .incomplete
      | kind :: rest => escape strings kind rest
    else .plain (1 + (tail.takeWhile (fun x => x.toNat != 27)).length)

def Width (stop : Nat) : Span → Prop
  | .incomplete => True
  | .sequence n => 2 ≤ n ∧ n ≤ stop
  | .plain n => 0 < n ∧ n ≤ stop

private theorem csiWidth (xs : WireBytes) (atByte : Nat)
    (le : 2 ≤ atByte) :
    Width (atByte + xs.length) (csi atByte xs) := by
  induction xs generalizing atByte with
  | nil => trivial
  | cons b bs ih =>
    rw [csi, List.length_cons]
    split
    · rw [show atByte + (bs.length + 1) = atByte + 1 + bs.length by omega]
      exact ih _ (by omega)
    split <;> simp only [Width] <;> omega

private theorem stringWidth (osc : Bool) (xs : WireBytes) (atByte : Nat)
    (le : 2 ≤ atByte) :
    Width (atByte + xs.length) (control osc atByte xs) := by
  induction xs generalizing atByte with
  | nil => trivial
  | cons b bs ih =>
    rw [control.eq_def, List.length_cons]
    dsimp only
    split
    · cases bs with
      | nil => trivial
      | cons d ds => simp only [List.length_cons]; split <;> simp only [Width] <;> omega
    split
    · simp only [Width]; omega
    rw [show atByte + (bs.length + 1) = atByte + 1 + bs.length by omega]
    exact ih _ (by omega)

theorem progress (strings : Bool) (b : BitVec 8) (xs : WireBytes) :
    Width (b :: xs).length (scan strings (b :: xs)) := by
  simp only [scan.eq_def, List.length_cons]
  split
  · cases xs with
    | nil => trivial
    | cons k tail =>
      simp only [List.length_cons,escape]
      rw [show tail.length + 1 + 1 = 2 + tail.length by omega]
      split
      · exact csiWidth tail 2 (by decide)
      split
      · exact stringWidth _ tail 2 (by decide)
      split
      · cases tail <;> simp [Width] <;> omega
      simp [Width]
  · have := (List.takeWhile_sublist (l := xs) (fun x => x.toNat != 27)).length_le
    simp only [Width]; omega

theorem boundaries :
    scan true [27,91,63] = .incomplete ∧ scan true [27,91,63,64] = .sequence 4 ∧
    scan true [27,91,63,255] = .sequence 3 ∧ scan true [27,93,65,27] = .incomplete ∧
    scan true [27,93,65,27,92] = .sequence 5 ∧ scan true [27,93,65,27,91] = .sequence 3 ∧
    scan true [27,93,7,65] = .sequence 3 ∧ scan true [27,80,7,65] = .incomplete ∧
    scan false [27,93,7,65] = .sequence 2 ∧ scan false [27,79] = .incomplete ∧
    scan true [255,0,27] = .plain 2 := by decide

end V2.Client.KeyScan

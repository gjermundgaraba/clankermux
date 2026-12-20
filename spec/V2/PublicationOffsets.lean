namespace V2.Publication

def cut (bytes : List Nat) (i : Nat) : Bool :=
  bytes[i]? == some 7 ||
    (bytes[i]? == some 92 && decide (0 < i) && bytes[i - 1]? == some 27)

def ends (bytes : List Nat) : List Nat :=
  (((List.range bytes.length).filter (cut bytes)).map (· + 1)).filter (· < bytes.length)
    ++ [bytes.length]

theorem complete (bytes : List Nat) : (ends bytes).getLast? = some bytes.length := by
  simp [ends]

theorem pieceBounds : ends [7, 27, 92, 27, 7, 27, 92] = [1, 3, 5, 7] := by decide

variable {T : Type}

def holdAt (limit : Nat) (xs : List (Nat × T)) :=
  (xs.takeWhile (·.1 != limit), xs.dropWhile (·.1 != limit))

def hold (base : Nat) (bytes : List Nat) (xs : List (Nat × T)) :=
  if bytes.getLast? == some 27 then holdAt (base + bytes.length) xs else (xs, [])

def resume (bytes : List Nat) (held : List (Nat × T)) :=
  let shift := if bytes.head? == some 92 then 1 else 0
  held.map fun x => (x.1 + shift, x.2)

theorem splitST (base : Nat) (chunk tail : List Nat) (earlier suffix : List (Nat × T))
    (n : T) (before : ∀ x ∈ earlier, x.1 < base + chunk.length + 1) :
    let final := base + chunk.length + 1
    let pending := (final, n) :: suffix
    hold base (chunk ++ [27]) (earlier ++ pending) = (earlier, pending) ∧
    resume (92 :: tail) pending = (final + 1, n) :: suffix.map (fun x => (x.1 + 1, x.2)) := by
  induction earlier with
  | nil => simp [hold, holdAt, resume, Nat.add_assoc]
  | cons x xs ih =>
    have neq := Nat.ne_of_lt (before x (by simp))
    specialize ih (fun y hy => before y (by simp [hy]))
    simp [hold, holdAt, resume, ← Nat.add_assoc, neq] at ih ⊢
    exact ih

theorem otherByte (b : Nat) (tail : List Nat) (held : List (Nat × T)) (ne : b ≠ 92) :
    resume (b :: tail) held = held := by
  simp [resume, ne]

end V2.Publication

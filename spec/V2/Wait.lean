namespace V2

inductive EscapeState where
  | ground | escape | intermediate | csi | control | controlEscape
  deriving DecidableEq, Repr

namespace EscapeState

def intermediateByte (n : Nat) : Bool × EscapeState :=
  if n = 27 then (false, .escape)
  else if 32 ≤ n ∧ n ≤ 47 then (false, .intermediate)
  else (decide (n ≠ 24 ∧ n ≠ 26 ∧ (n < 48 ∨ 126 < n)), .ground)

def escapeByte (n : Nat) : Bool × EscapeState :=
  if n = 91 then (false, .csi)
  else if n ∈ [80, 88, 93, 94, 95] then (false, .control)
  else intermediateByte n

def step (state : EscapeState) (byte : UInt8) : Bool × EscapeState :=
  let n := byte.toNat
  match state with
  | .ground => if n = 27 then (false, .escape) else (true, .ground)
  | .escape => escapeByte n
  | .intermediate => intermediateByte n
  | .csi =>
    if n = 27 then (false, .escape)
    else if n ∈ [9, 10, 13] then (true, .csi)
    else if n ∈ [24, 26] ∨ 64 ≤ n then (false, .ground)
    else (false, .csi)
  | .control =>
    if n = 27 then (false, .controlEscape)
    else if n ∈ [7, 24, 26] then (false, .ground)
    else (false, .control)
  | .controlEscape => if n = 92 then (false, .ground) else escapeByte n

end EscapeState

namespace Wait

structure Chunk where
  start : Nat
  bytes : List UInt8
  deriving DecidableEq, Repr

def unscanned (scanned capacity : Nat) (history : List UInt8) : Option Chunk :=
  if history.length < scanned then none else
  let start := max scanned (history.length - capacity)
  some ⟨start, history.drop start⟩

theorem noOverlap {scanned capacity : Nat} {history : List UInt8} {chunk : Chunk}
    (read : unscanned scanned capacity history = some chunk) :
    scanned ≤ chunk.start ∧ chunk.start + chunk.bytes.length = history.length ∧
    (chunk.start ≠ scanned ↔ scanned + capacity < history.length) := by
  unfold unscanned at read
  split at read
  · contradiction
  simp only [Option.some.injEq] at read
  subst chunk
  simp only [List.length_drop]
  omega

def keep (b : UInt8) : Bool :=
  decide (b.toNat = 9 ∨ b.toNat = 10 ∨ (32 ≤ b.toNat ∧ b.toNat ≠ 127))

def project (state : EscapeState) (start : Nat) : List UInt8 → EscapeState × List UInt8 × List Nat
  | [] => (state, [], [])
  | b :: bs =>
    let (text, next) := state.step b
    let (finish, bytes, offsets) := project next (start + 1) bs
    if text && keep b then (finish, b :: bytes, start :: offsets)
    else (finish, bytes, offsets)

theorem splitProjection (state : EscapeState) (start : Nat) (xs ys : List UInt8) :
    let a := project state start xs
    let b := project a.1 (start + xs.length) ys
    project state start (xs ++ ys) = (b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2) := by
  induction xs generalizing state start with
  | nil => simp [project]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, project, ih, Nat.add_assoc, Nat.add_comm 1]
    split <;> rfl

structure Window where
  scanned : Nat
  state : EscapeState
  bytes : List UInt8
  offsets : List Nat
  deriving DecidableEq, Repr

def initial (offset : Nat) : Window := ⟨offset, .ground, [], []⟩

def extend (w : Window) (chunk : Chunk) : Window :=
  let prior := if chunk.start = w.scanned then w else initial chunk.start
  let (state, bytes, offsets) := project prior.state chunk.start chunk.bytes
  ⟨chunk.start + chunk.bytes.length, state, prior.bytes ++ bytes, prior.offsets ++ offsets⟩

theorem restart (w : Window) (chunk : Chunk) (gap : w.scanned < chunk.start) :
    extend w chunk = extend (initial chunk.start) chunk := by
  simp [extend, initial, Nat.ne_of_gt gap]

def raw (offsets : List Nat) (i : Nat) : Nat :=
  offsets[i]?.getD (offsets.getLast?.getD 0 + 1)

def locate (w : Window) (i j : Nat) : Nat × Nat :=
  let start := if w.offsets = [] then w.scanned else raw w.offsets i
  (start, if i < j then raw w.offsets (j - 1) + 1 else start)

def literal (bytes needle : List UInt8) : Option Nat :=
  (List.range (bytes.length + 1)).find? (fun i => needle.isPrefixOf (bytes.drop i))

theorem earliest {bytes needle : List UInt8} {i : Nat} (hit : literal bytes needle = some i) :
    needle <+: bytes.drop i ∧ ∀ j < i, ¬ needle <+: bytes.drop j := by
  simp [literal] at hit
  refine ⟨hit.1, fun j hj => ?_⟩
  simp [← List.isPrefixOf_iff_prefix, hit.2.2 j hj]

def regex (findAt : List UInt8 → Nat → Option (Nat × Nat)) (prior : Window) (chunk : Chunk) :=
  let old := if chunk.start = prior.scanned then prior.bytes.length else 0
  findAt (extend prior chunk).bytes (old - 65536)

def Finds (findAt : List UInt8 → Nat → Option (Nat × Nat))
    (accepts : List UInt8 → Nat → Nat → Prop) : Prop :=
  ∀ bytes start, start ≤ bytes.length →
    match findAt bytes start with
    | none => ∀ i j, start ≤ i → ¬ accepts bytes i j
    | some (i,j) => start ≤ i ∧ i ≤ j ∧ j ≤ bytes.length ∧ accepts bytes i j ∧
      ∀ k l, start ≤ k → accepts bytes k l → i ≤ k

theorem inReach {findAt accepts} (engine : Finds findAt accepts) (prior : Window) (chunk : Chunk)
    (i j : Nat) (within : chunk.start = prior.scanned → prior.bytes.length ≤ i + 65536)
    (valid : accepts (extend prior chunk).bytes i j) :
    ∃ a b, regex findAt prior chunk = some (a,b) ∧ a ≤ i ∧ a ≤ b ∧
      b ≤ (extend prior chunk).bytes.length ∧ accepts (extend prior chunk).bytes a b := by
  let start := (if chunk.start = prior.scanned then prior.bytes.length else 0) - 65536
  have eligible : start ≤ i := by unfold start; split <;> omega
  have bound : start ≤ (extend prior chunk).bytes.length := by
    unfold start extend
    apply Nat.le_trans (Nat.sub_le _ _)
    split
    · simp
    · exact Nat.zero_le _
  specialize engine _ start bound
  unfold regex
  dsimp only
  split at engine
  · exact False.elim (engine i j eligible valid)
  · rename_i a b hit
    exact ⟨a,b,hit,engine.2.2.2.2 i j eligible valid,engine.2.1,engine.2.2.1,engine.2.2.2.1⟩

def compact (w : Window) : Window :=
  if w.bytes.length ≤ 262144 then w
  else
    let cut := w.bytes.length - 131072
    { w with bytes := w.bytes.drop cut, offsets := w.offsets.drop cut }

theorem keepsReach (w : Window) :
    (compact w).bytes.drop ((compact w).bytes.length - 65536) = w.bytes.drop (w.bytes.length - 65536) ∧
      (compact w).bytes.length ≤ 262144 := by
  unfold compact
  split
  · simp_all
  simp only [List.length_drop, List.drop_drop]
  constructor
  · apply congrArg (fun n => w.bytes.drop n)
    omega
  · omega

theorem splitColor :
    let first := extend (initial 0) ⟨0, [97, 27, 91]⟩
    let both := extend first ⟨3, [51, 49, 109, 98]⟩
    both.bytes = [97, 98] ∧ locate both 0 2 = (0, 7) ∧
      (extend first ⟨4, [49, 109, 98]⟩).bytes = [49, 109, 98] := by
  decide

end Wait
end V2

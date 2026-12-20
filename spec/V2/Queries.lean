import V2.Colors
import V2.Input

namespace V2.Queries

inductive Family where
  | device | kitty | version | capabilities | colors | scheme | size | program | clipboard
  deriving DecidableEq

def families : List Family :=
  [.device, .kitty, .version, .capabilities, .colors, .scheme, .size, .program, .clipboard]

theorem complete : families.Nodup ∧ ∀ q : Family, q ∈ families := by
  exact ⟨by decide, fun q => by cases q <;> decide⟩

inductive Source where
  | terminal | version | terminfo | effective | scheme | dimensions | support | silent
  deriving DecidableEq

def source : Family → Source
  | .device | .kitty => .terminal
  | .version => .version
  | .capabilities => .terminfo
  | .colors => .effective
  | .scheme => .scheme
  | .size => .dimensions
  | .program => .support
  | .clipboard => .silent

theorem noRead (q : Family) : source q = .silent ↔ q = .clipboard := by
  cases q <;> decide

def scale : Nat := 10^12

private def fifth (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if mid^5 ≤ target then fifth target n mid hi else fifth target n lo (mid-1)

def linear (channel : UInt8) : Nat :=
  let n := channel.toNat
  if n ≤ 10 then scale * 25 * n / (255 * 323)
  else fifth (scale^5 * (200 * n + 11 * 255)^12 / (211 * 255)^12) 40 0 scale

private theorem floorAux (target n lo hi : Nat)
    (order : lo ≤ hi) (room : hi - lo < 2^n) (low : lo^5 ≤ target) (high : target < (hi+1)^5) :
    let v := fifth target n lo hi
    v^5 ≤ target ∧ target < (v+1)^5 := by
  induction n generalizing lo hi with
  | zero =>
    have h : hi = lo := by simp at room; omega
    subst hi
    exact ⟨low,high⟩
  | succ n ih =>
    simp only [fifth]
    by_cases eq : lo = hi
    · subst hi
      have mid : (lo + lo + 1) / 2 = lo := by omega
      rw [mid,ite_eq_left low]
      exact ih lo lo order (by simp; exact Nat.pow_pos (by decide)) low high
    · rw [Nat.pow_succ] at room
      split
      · apply ih _ _ (by omega) (by omega) (by assumption) high
      · next h =>
        have pos : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
        exact ih _ _ (by omega) (by omega) low (by rw [pos]; exact Nat.lt_of_not_le h)

def scaled (n : Nat) := scale^5 * (200 * n + 11 * 255)^12 / (211 * 255)^12

theorem floorHigh (c : UInt8) (high : 10 < c.toNat) :
    (linear c)^5 ≤ scaled c.toNat ∧ scaled c.toNat < (linear c + 1)^5 := by
  simp only [linear, Nat.not_le.mpr high, ↓reduceIte]
  apply floorAux _ _ _ _ (by decide) (by decide) (by simp)
  have byte : c.toNat < 256 := c.toNat_lt
  have small : (200 * c.toNat + 11 * 255)^12 ≤ (211 * 255)^12 :=
    Nat.pow_le_pow_left (by omega) _
  have upper : scaled c.toNat ≤ scale^5 := Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ small)
  exact Nat.lt_of_le_of_lt upper (by decide +kernel)

def weighted (c : Color) := 2126 * linear c.red + 7152 * linear c.green + 722 * linear c.blue

def threshold := 5000 * scale

def belowHalf (c : Color) := decide (weighted c < threshold)

theorem separate (r g b : UInt8) :
    let sum := weighted ⟨r,0,0⟩ + weighted ⟨0,g,0⟩ + weighted ⟨0,0,b⟩
    weighted ⟨r,g,b⟩ = sum ∧ belowHalf ⟨r,g,b⟩ = decide (sum < threshold) := by
  have zero : linear 0 = 0 := by decide +kernel
  intro sum
  have eq : weighted ⟨r,g,b⟩ = sum := by simp [sum,weighted,zero]
  exact ⟨eq,congrArg (fun n => decide (n < threshold)) eq⟩

structure Size where
  cols : Nat
  rows : Nat
  width : Nat
  height : Nat
  deriving DecidableEq

def size (cols rows : Nat) (width height : Option Nat) : Size :=
  ⟨cols,rows,width.getD 0,height.getD 0⟩

def flush (buffer : List UInt8) (port : Input.Endpoint)
    (accept : Input.UnitData → Nat → Bool) :=
  if buffer.isEmpty then none else some (Input.attempt port accept ⟨buffer,none⟩)

end V2.Queries

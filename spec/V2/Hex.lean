module
@[expose] public section
namespace V2.Hex

def digit (x : UInt8) : Option Nat :=
  let n := x.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def byte (plus : Bool) (hi lo : UInt8) : Option UInt8 := do
  let a ← if plus && hi == 43 then some 0 else digit hi
  let b ← digit lo
  some (UInt8.ofNat (16*a + b))

def parse (plus : Bool) : List UInt8 → Option (UInt8 × UInt8 × UInt8)
  | [hash,a,b,c,d,e,f] => do
    guard (hash == 35 && [a,b,c,d,e,f].all (· < 128))
    return (← byte plus a b, ← byte plus c d, ← byte plus e f)
  | _ => none

theorem accepted (xs : List UInt8) (r g b : UInt8) (strict : parse false xs = some (r,g,b)) :
    parse true xs = some (r,g,b) := by
  have pair (a b : UInt8) : byte true a b = byte false a b ∨ byte false a b = none := by
    by_cases plus : a = 43
    · right; subst a; rfl
    left; simp [byte,plus]
  unfold parse at *
  split at strict
  · next h a x c y e z =>
      rcases pair a x with ax|ax <;> rcases pair c y with cy|cy <;> rcases pair e z with ez|ez <;>
        simp [ax,cy,ez] at strict ⊢ <;> simp_all
  · cases strict

theorem tolerance :
    parse false [35,43,102,43,70,43,53] = none ∧
    parse true [35,43,102,43,70,43,53] = some (15,15,5) := by decide +kernel

end V2.Hex

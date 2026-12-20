import Utf8Damaged

open Aeneas Aeneas.Std Result utf8step V2.Utf8
namespace Utf8Width

def lookup (a : UInt8) : Std.Usize :=
  UScalar.ofNatCore (widths[a.toNat]?.getD 0) (by
    rw [table, Option.getD_some]
    unfold width
    split_ifs <;> scalar_tac)

theorem fetched (a : UInt8) : widths[a.toNat]? = some (lookup a).val := by
  rw [lookup, UScalar.ofNatCore_val_eq, table]
  rfl

def scan (b : ByteArray) : Nat → Nat → ByteArray → Result ByteArray
  | 0, i, acc => if i = b.size then ok acc else fail .panic
  | fuel + 1, i, acc => do
    if h : i < b.size then
      let result ← step (byte b[i]) (byte (safe b (i+1))) (byte (safe b (i+2)))
        (byte (safe b (i+3))) (lookup b[i])
      let next := i + result.1.val
      let out := if result.2 then b.extract i next else "�".toByteArray
      scan b fuel next (acc ++ out)
    else ok acc

theorem suffix (b : ByteArray) (fuel i : Nat) (acc : String)
    (fits : i ≤ b.size) (room : b.size - i ≤ fuel) :
    scan b fuel i acc.toByteArray = ok (V2.lossy.go b i acc).toByteArray := by
  induction fuel generalizing i acc with
  | zero =>
    have eof : i = b.size := by omega
    rw [scan, ite_eq_left eof, V2.lossy.go, ite_eq_right (by omega)]
  | succ fuel ih =>
    rw [scan]
    by_cases more : i < b.size
    · obtain ⟨n,v,run,next⟩ := converted b i more _ (fetched b[i]) acc
      have len := (matchesStep b i more _ n (fetched b[i]) v run).2
      rw [dite_eq_left more,run,bind_ok]
      cases v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at next ⊢
        rw [next.1] at len
        change n.val = 1 + V2.extraBytes b i at len
        have bound : i + n.val ≤ b.size := by
          unfold V2.extraBytes at len
          split_ifs at len <;> omega
        rw [next.2, ← ih _ _ bound (by omega), String.toByteArray_push]
        rfl
      | true =>
        simp only [↓reduceIte] at next ⊢
        obtain ⟨ch,decoded,eq⟩ := next
        rw [decoded] at len
        change n.val = ch.utf8Size at len
        have bound := ByteArray.le_size_of_utf8DecodeChar?_eq_some decoded
        have pos := ch.utf8Size_pos
        have same := ByteArray.utf8EncodeChar_utf8DecodeChar (b := b) (i := i)
          (h := by simp [decoded])
        simp only [ByteArray.utf8DecodeChar,decoded,Option.get_some] at same
        rw [eq,len,← ih _ _ bound (by omega),String.toByteArray_push,List.utf8Encode_singleton,same]
    · rw [dite_eq_right more,V2.lossy.go,ite_eq_right more]

def decode (bytes : List UInt8) : Result ByteArray :=
  scan bytes.toByteArray bytes.length 0 .empty

theorem complete (bytes : List UInt8) :
    decode bytes = ok (V2.lossy bytes).toByteArray := by
  exact suffix bytes.toByteArray bytes.length 0 "" (by omega) (by simp)

end Utf8Width

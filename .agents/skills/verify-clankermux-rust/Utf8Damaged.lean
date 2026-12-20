import Utf8Advance
import V2.Utf8Tag

open Aeneas Aeneas.Std Result utf8step
namespace Utf8Width
open V2.Utf8

def extra (a b c : UInt8) : Nat :=
  if V2.secondByte a b then
    if 240 ≤ a && c.isUTF8ContinuationByte then 2 else 1
  else 0

private theorem outside (a b : UInt8) (bound : a < 224 ∨ 245 ≤ a) :
    V2.secondByte a b = false := by
  change a.toNat < 224 ∨ 245 ≤ a.toNat at bound
  unfold V2.secondByte
  split <;> first | contradiction | (simp [UInt8.le_iff_toNat_le]; intro; omega)

theorem invalid (a b c d : UInt8) (bad : (advance a b c d).2 = false) :
    (advance a b c d).1 = 1 + extra a b c := by
  by_cases inRange : a < 224 ∨ 245 ≤ a
  · simp only [extra, outside a b inRange,Bool.false_eq_true,↓reduceIte]
    unfold advance at *
    simp only [UInt8.lt_iff_toNat_lt,UInt8.le_iff_toNat_le,UInt8.reduceToNat] at *
    split_ifs at * <;> first | rfl | omega
  change ¬(a.toNat < 224 ∨ 245 ≤ a.toNat) at inRange
  have left : ¬a < 128 := show ¬a.toNat < 128 by omega
  have right : ¬a < 194 := show ¬a.toNat < 194 by omega
  have first : ¬a < 224 := show ¬a.toNat < 224 by omega
  have last : a < 245 := show a.toNat < 245 by omega
  simp only [advance,extra,ite_eq_right left,ite_eq_right right,ite_eq_right first,ite_eq_left last] at *
  cases h : V2.secondByte a b <;> cases i : c.isUTF8ContinuationByte <;>
    cases j : d.isUTF8ContinuationByte <;> by_cases k : a < 240 <;>
    simp [h,i,j,k,← UInt8.not_lt] at bad ⊢


theorem source (b : ByteArray) (i : Nat) (fits : i < b.size) :
    extra b[i] (safe b (i+1)) (safe b (i+2)) = V2.extraBytes b i := by
  by_cases second : i + 1 < b.size
  · by_cases third : i + 2 < b.size
    · simp [extra,safe,V2.extraBytes,second,third]
    · simp [extra,safe,V2.extraBytes,second,third,
        show (0:UInt8).isUTF8ContinuationByte = false by decide]
  have impossible (a : UInt8) : V2.secondByte a 0 = false := by
    unfold V2.secondByte
    split <;> simp [UInt8.isUTF8ContinuationByte]
  simp [extra,safe,V2.extraBytes,second,impossible]

theorem matchesStep (b : ByteArray) (i : Nat) (fits : i < b.size)
    (w n : Std.Usize) (actual : widths[b[i].toNat]? = some w.val) (valid : Bool)
    (call : step (byte b[i]) (byte (safe b (i+1))) (byte (safe b (i+2))) (byte (safe b (i+3))) w =
      ok (n,valid)) :
    valid = (b.utf8DecodeChar? i).isSome ∧
    n.val = match b.utf8DecodeChar? i with
      | some ch => ch.utf8Size
      | none => 1 + V2.extraBytes b i := by
  obtain ⟨len,run,value⟩ := checked b[i] (safe b (i+1)) (safe b (i+2)) (safe b (i+3)) w actual
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (run.symm.trans call))
  have yes (a x y z : UInt8) :
      ((advance a x y z).2 = true ↔ acceptable a x y z) ∧
      ((advance a x y z).2 = true → (advance a x y z).1 = count a) := by
    unfold advance acceptable count
    simp only [UInt8.lt_iff_toNat_lt,UInt8.reduceToNat]
    split_ifs <;> simp <;> grind
  obtain ⟨accepted,wide⟩ := yes b[i] (safe b (i+1)) (safe b (i+2)) (safe b (i+3))
  rw [← accept b i fits] at accepted
  refine ⟨Bool.eq_iff_iff.mpr accepted,?_⟩
  rw [value]
  cases h : b.utf8DecodeChar? i with
  | some ch =>
    rw [wide (accepted.mpr (by simp [h]))]
    exact (consumed fits h).symm
  | none =>
    have no := Bool.eq_iff_iff.mpr accepted
    rw [h,Option.isSome_none] at no
    rw [invalid _ _ _ _ no,source]

theorem converted (b : ByteArray) (i : Nat) (fits : i < b.size)
    (w : Std.Usize) (actual : widths[b[i].toNat]? = some w.val) (acc : String) :
    ∃ len : Std.Usize, ∃ valid,
      step (byte b[i]) (byte (safe b (i+1))) (byte (safe b (i+2))) (byte (safe b (i+3))) w =
        ok (len,valid) ∧
      if valid then
        ∃ ch, b.utf8DecodeChar? i = some ch ∧
          V2.lossy.go b i acc = V2.lossy.go b (i + len.val) (acc.push ch)
      else b.utf8DecodeChar? i = none ∧
        V2.lossy.go b i acc = V2.lossy.go b (i + len.val) (acc.push '�') := by
  obtain ⟨n,run,_⟩ := checked b[i] (safe b (i+1)) (safe b (i+2)) (safe b (i+3)) w actual
  refine ⟨_,_,run,?_⟩
  obtain ⟨decision,take⟩ := matchesStep b i fits w n actual _ run
  rw [decision,take]
  cases h : b.utf8DecodeChar? i with
  | some ch =>
    refine ⟨ch,rfl,?_⟩
    rw [V2.lossy.go,ite_eq_left fits,h]
  | none =>
    refine ⟨rfl,?_⟩
    rw [V2.lossy.go,ite_eq_left fits,h]
    simp [Nat.add_assoc]

end Utf8Width

import Utf8Step.Width
import Utf8Step.Funs
import V2.Lossy

open Aeneas Aeneas.Std Result utf8step
namespace Utf8Width

def byte (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

def width (b : UInt8) : Nat :=
  if b < 128 then 1 else if b < 194 then 0 else if b < 224 then 2
  else if b < 240 then 3 else if b < 245 then 4 else 0

set_option maxRecDepth 2048 in
theorem table (b : UInt8) : widths[b.toNat]? = some (width b) := by
  have all : ∀ i : Fin 256, widths[i.val]? = some (width i.val.toUInt8) := by decide +kernel
  simpa using all ⟨b.toNat,b.toNat_lt⟩

theorem mask (b : UInt8) :
    (byte b &&& 192#u8 != step.TAG_CONT_U8) = !b.isUTF8ContinuationByte := by
  unfold step.TAG_CONT_U8
  have all : ∀ i : Fin 256,
      (byte i.val.toUInt8 &&& 192#u8 != 128#u8) = !i.val.toUInt8.isUTF8ContinuationByte := by
    decide +kernel
  simpa using all ⟨b.toNat,b.toNat_lt⟩

private def observed (actual : Result Bool) : Option Bool :=
  match actual.match with
  | .ok v => some v
  | _ => none

set_option maxHeartbeats 1500000 in
theorem second (a b : UInt8) (large : 224 ≤ a.toNat) (small : a.toNat < 245) :
    (if a.toNat < 240 then valid3 else valid4) (byte a) (byte b) = ok (V2.secondByte a b) := by
  have all : ∀ i : Fin 21, ∀ j : Fin 256,
      let x := (224 + i.val).toUInt8
      let y := j.val.toUInt8
      observed ((if x.toNat < 240 then valid3 else valid4) (byte x) (byte y)) =
        some (V2.secondByte x y) := by decide +kernel
  have proof := all ⟨a.toNat - 224,by omega⟩ ⟨b.toNat,b.toNat_lt⟩
  simp only [Nat.add_sub_of_le large,show a.toNat.toUInt8 = a by simp,show b.toNat.toUInt8 = b by simp] at proof
  generalize (if a.toNat < 240 then valid3 else valid4) (byte a) (byte b) = value at proof ⊢
  cases value <;> simp [observed] at proof ⊢
  exact proof

end Utf8Width

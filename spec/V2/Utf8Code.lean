import V2.Lossy

open ByteArray.utf8DecodeChar?
namespace V2.Utf8

private theorem shifted (a b : Nat) (i : Nat) (ha : a < 256) (hi : i ≤ 18) (hb : b < 2^i) :
    (a <<< i % 2^32 ||| b) = 2^i * a + b := by
  have upper : 2^i ≤ 2^18 := Nat.pow_le_pow_right (by decide) hi
  have enough : a <<< i < 2^32 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mul_le_mul (Nat.le_of_lt ha) upper
    omega
  rw [Nat.mod_eq_of_lt enough,← Nat.shiftLeft_add_eq_or_of_lt hb,Nat.shiftLeft_eq,Nat.mul_comm]

private theorem mask (b : UInt8) : b.toNat &&& 63 = b.toNat % 64 :=
  Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem two (a b : UInt8) :
    (assemble₂Unchecked a b).toNat = 64 * (a.toNat % 32) + b.toNat % 64 := by
  have small : a.toNat &&& 31 = a.toNat % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
  simp only [assemble₂Unchecked,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,
    UInt8.toNat_toUInt32,UInt8.toNat_and,UInt8.reduceToNat,Nat.reduceMod,small,mask]
  rw [shifted _ _ 6 (by omega) (by decide) (by omega)]

theorem three (a b c : UInt8) :
    (assemble₃Unchecked a b c).toNat =
      4096 * (a.toNat % 16) + (64 * (b.toNat % 64) + c.toNat % 64) := by
  have small : a.toNat &&& 15 = a.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  simp only [assemble₃Unchecked,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,
    UInt8.toNat_toUInt32,UInt8.toNat_and,UInt8.reduceToNat,Nat.reduceMod,small,mask,Nat.or_assoc]
  rw [shifted _ _ 6 (by omega) (by decide) (by omega),shifted _ _ 12 (by omega) (by decide) (by omega)]

theorem four (a b c d : UInt8) :
    (assemble₄Unchecked a b c d).toNat = 262144 * (a.toNat % 8) +
      (4096 * (b.toNat % 64) + (64 * (c.toNat % 64) + d.toNat % 64)) := by
  have small : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod _ 3
  simp only [assemble₄Unchecked,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.reduceToNat,
    UInt8.toNat_toUInt32,UInt8.toNat_and,UInt8.reduceToNat,Nat.reduceMod,small,mask,Nat.or_assoc]
  rw [shifted _ _ 6 (by omega) (by decide) (by omega),shifted _ _ 12 (by omega) (by decide) (by omega),
    shifted _ _ 18 (by omega) (by decide) (by omega)]

private theorem valid (b : UInt8) :
    b.isUTF8ContinuationByte = true ↔ 128 ≤ b.toNat ∧ b.toNat < 192 :=
  UInt8.isUTF8ContinuationByte_iff_le_and_lt

theorem twoBytes (a b : UInt8) (lower : 192 ≤ a.toNat) (upper : a.toNat < 224) :
    verify₂ a b = true ↔ 194 ≤ a.toNat ∧ b.isUTF8ContinuationByte = true := by
  simp [verify₂,UInt32.le_iff_toNat_le,two]
  rw [valid];omega

theorem threeBytes (a b c : UInt8) (lower : 224 ≤ a.toNat) (upper : a.toNat < 240) :
    verify₃ a b c = true ↔ secondByte a b ∧ c.isUTF8ContinuationByte = true := by
  simp [verify₃,UInt32.le_iff_toNat_le,UInt32.lt_iff_toNat_lt,three]
  unfold secondByte
  split <;> simp [valid,UInt8.le_iff_toNat_le,← UInt8.toNat_inj] at * <;> omega

theorem fourBytes (a b c d : UInt8) (lower : 240 ≤ a.toNat) (upper : a.toNat < 248) :
    verify₄ a b c d = true ↔ a.toNat < 245 ∧ secondByte a b ∧
      c.isUTF8ContinuationByte = true ∧ d.isUTF8ContinuationByte = true := by
  simp [verify₄,UInt32.le_iff_toNat_le,four]
  unfold secondByte
  split <;> simp [valid,UInt8.le_iff_toNat_le,← UInt8.toNat_inj] at * <;> omega

end V2.Utf8

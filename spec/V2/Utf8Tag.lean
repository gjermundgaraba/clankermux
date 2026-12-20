import V2.Utf8Code

open ByteArray.utf8DecodeChar?
namespace V2.Utf8

def tag (a : UInt8) : FirstByte :=
  if a.toNat < 128 then .done
  else if a.toNat < 192 then .invalid
  else if a.toNat < 224 then .oneMore
  else if a.toNat < 240 then .twoMore
  else if a.toNat < 248 then .threeMore
  else .invalid

def count (a : UInt8) : Nat :=
  if a.toNat < 128 then 1 else if a.toNat < 224 then 2 else if a.toNat < 240 then 3 else 4

private def flags (a : UInt8) : Bool :=
  match parseFirstByte a,tag a with
  | .invalid,.invalid | .done,.done | .oneMore,.oneMore | .twoMore,.twoMore
  | .threeMore,.threeMore => true
  | _,_ => false

theorem translation (a : UInt8) : parseFirstByte a = tag a := by
  have all : ∀ i : Fin 256, flags i.val.toUInt8 := by decide +kernel
  have raw := all ⟨a.toNat,a.toNat_lt⟩
  simp only [show a.toNat.toUInt8 = a by simp,flags] at raw
  cases h : parseFirstByte a <;> cases g : tag a <;> simp_all

theorem consumed {b : ByteArray} {i : Nat} (pos : i < b.size)
    {ch : Char} (success : b.utf8DecodeChar? i = some ch) : ch.utf8Size = count b[i] := by
  have all : ∀ i : Fin 256, if h : i.val.toUInt8.IsUTF8FirstByte then
      i.val.toUInt8.utf8ByteSize h = count i.val.toUInt8 else True := by decide +kernel
  have valid : (b.utf8DecodeChar? i).isSome := by simp [success]
  have size := ByteArray.utf8Size_utf8DecodeChar (h := valid)
  have eq : b.utf8DecodeChar i valid = ch := by simp [ByteArray.utf8DecodeChar,success]
  rw [← eq,size]
  have raw := all ⟨b[i].toNat,b[i].toNat_lt⟩
  simp only [show b[i].toNat.toUInt8 = b[i] by simp] at raw
  rwa [dite_eq_left (ByteArray.isUTF8FirstByte_of_isSome_utf8DecodeChar? valid)] at raw

def safe (b : ByteArray) (i : Nat) : UInt8 := b[i]?.getD 0

private theorem missing (b : ByteArray) (i : Nat) (missing : ¬i < b.size) :
    (safe b i).isUTF8ContinuationByte = false := by
  simp [safe,missing]
  decide

def acceptable (a b c d : UInt8) : Prop :=
  a.toNat < 128 ∨
    (194 ≤ a.toNat ∧ a.toNat < 224 ∧ b.isUTF8ContinuationByte) ∨
    (224 ≤ a.toNat ∧ a.toNat < 245 ∧ secondByte a b ∧
      c.isUTF8ContinuationByte ∧ (a.toNat < 240 ∨ d.isUTF8ContinuationByte))

private def verify (a : UInt8) (b : ByteArray) (i : Nat) : FirstByte → Bool
  | .invalid => false
  | .done => true
  | .oneMore => if h : i+1 < b.size then verify₂ a b[i+1] else false
  | .twoMore => if h : i+2 < b.size then verify₃ a b[i+1] b[i+2] else false
  | .threeMore => if h : i+3 < b.size then verify₄ a b[i+1] b[i+2] b[i+3] else false

theorem accept (b : ByteArray) (i : Nat) (pos : i < b.size) :
    (b.utf8DecodeChar? i).isSome = true ↔
      acceptable b[i] (safe b (i+1)) (safe b (i+2)) (safe b (i+3)) := by
  have tagAt : b.validateUTF8At i = verify b[i] b i (parseFirstByte b[i]) := by
    rw [ByteArray.validateUTF8At,dite_eq_left pos]
    split <;> rename_i h <;> simp [verify₁,h,verify]
  rw [← ByteArray.validateUTF8At_eq_isSome_utf8DecodeChar?,tagAt]
  generalize aEq : b[i] = a
  have tagEq := translation a
  unfold tag at tagEq
  unfold acceptable
  split at tagEq
  · rename_i lt
    simp [verify,tagEq,lt]
  split at tagEq
  · simp [verify,tagEq] <;> grind
  split at tagEq
  · rename_i lt
    by_cases fits : i + 1 < b.size
    · simp [verify,tagEq,fits,safe,twoBytes a _ (by omega) lt] <;> grind
    · simp [verify,tagEq,fits,missing b (i+1) fits] <;> grind
  split at tagEq
  · rename_i lt
    by_cases fits : i + 2 < b.size
    · have after : i + 1 < b.size := by omega
      simp [verify,tagEq,fits,after,safe,threeBytes a _ _ (by omega) lt] <;> grind
    · simp [verify,tagEq,fits,missing b (i+2) fits] <;> grind
  split at tagEq
  · rename_i lt
    by_cases fits : i + 3 < b.size
    · have after : i + 1 < b.size := by omega
      have penult : i + 2 < b.size := by omega
      simp [verify,tagEq,fits,after,penult,safe,fourBytes a _ _ _ (by omega) lt] <;> grind
    · simp [verify,tagEq,fits,missing b (i+3) fits] <;> grind
  simp [verify,tagEq] <;> grind

end V2.Utf8

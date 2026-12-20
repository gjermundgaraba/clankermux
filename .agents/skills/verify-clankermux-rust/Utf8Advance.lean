import Utf8Width
import Library

open Aeneas Aeneas.Std Result utf8step
namespace Utf8Width

def advance (a b c d : UInt8) : Nat × Bool :=
  if a < 128 then (1,true)
  else if a < 194 then (1,false)
  else if a < 224 then if b.isUTF8ContinuationByte then (2,true) else (1,false)
  else if a < 245 then
    if !V2.secondByte a b then (1,false)
    else if !c.isUTF8ContinuationByte then (2,false)
    else if a < 240 then (3,true)
    else if d.isUTF8ContinuationByte then (4,true)
    else (3,false)
  else (1,false)

def Agrees (r : Result (Std.Usize × Bool)) (v : Nat × Bool) : Prop :=
  ∃ n : Std.Usize, r = ok (n,v.2) ∧ n.val = v.1

private theorem inc (x y : Std.Usize) (h : y.val = x.val + 1) :
    x + 1#usize = ok y := by
  obtain ⟨z,run,same⟩ := specResult (UScalar.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  rw [run,UScalar.eq_of_val_eq (show z.val = y.val by scalar_tac)]

theorem checked (a b c d : UInt8) (w : Std.Usize) (actual : widths[a.toNat]? = some w.val) :
    Agrees (step (byte a) (byte b) (byte c) (byte d) w) (advance a b c d) := by
  have add1 := inc 0#usize 1#usize (by scalar_tac)
  have add2 := inc 1#usize 2#usize (by scalar_tac)
  have add3 := inc 2#usize 3#usize (by scalar_tac)
  have add4 := inc 3#usize 4#usize (by scalar_tac)
  have lt : byte a < 128#u8 ↔ a < 128 := by
    change (byte a).val < (128#u8).val ↔ a.toNat < 128
    rfl
  have same := Option.some.inj (actual.symm.trans (table a))
  simp only [step,add1,bind_ok,lt,same,width,advance]
  by_cases ascii : a < 128
  · simp [ascii,Agrees]
  simp only [ite_eq_right ascii]
  by_cases invalid : a < 194
  · simp [invalid,Agrees]
  simp only [ite_eq_right invalid]
  by_cases two : a < 224
  · simp only [ite_eq_left two, lift,bind_ok,mask,add2]
    cases h : b.isUTF8ContinuationByte <;> simp [Agrees]
  simp only [ite_eq_right two]
  have large : 224 ≤ a.toNat := Nat.le_of_not_lt two
  by_cases three : a < 240
  · have good := second a b large (Nat.lt_trans (show a.toNat < 240 from three) (by decide))
    rw [ite_eq_left (show a.toNat < 240 from three)] at good
    simp only [ite_eq_left three, ite_eq_left (show a < 245 from Nat.lt_trans (show a.toNat < 240 from three) (by decide)),good,lift,bind_ok,mask,add2,add3]
    cases h : V2.secondByte a b <;> cases i : c.isUTF8ContinuationByte <;>
      simp [Agrees]
  simp only [ite_eq_right three]
  by_cases four : a < 245
  · have good := second a b large four
    rw [ite_eq_right (show ¬a.toNat < 240 from three)] at good
    simp only [ite_eq_left four,good,lift,bind_ok,mask,add2,add3,add4]
    cases h : V2.secondByte a b <;> cases i : c.isUTF8ContinuationByte <;>
      cases j : d.isUTF8ContinuationByte <;>
      simp [Agrees]
  · simp [four,Agrees]

end Utf8Width

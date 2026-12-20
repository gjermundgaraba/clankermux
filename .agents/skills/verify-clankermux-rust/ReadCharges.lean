import Charges.Funs
import Proof
import V2.ReadText
open Aeneas Aeneas.Std Result readtext
open V2.Json

namespace ReadCharges

def cost (n : Nat) : Nat := if n < 128 then charBytes (Char.ofNat n) else 1

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ i : Fin 256, byteCosts[i.val]? = some (cost i.val) := by
  decide +kernel

theorem scalar (c : Char) :
    ((String.utf8EncodeChar c).map (fun b => cost b.toNat)).sum = charBytes c := by
  by_cases small : c.toNat ≤ 127
  · simp only [String.utf8EncodeChar, ← show c.toNat = c.val.toNat by rfl, ite_eq_left small,
      List.map_cons, List.map_nil, List.sum_singleton, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (show c.toNat < 2^8 by omega), cost, ite_eq_left (show c.toNat < 128 by omega),
      Char.ofNat_toNat]
  have large : charBytes c = c.utf8Size := by
    unfold charBytes escaped
    split <;> try contradiction
    rw [ite_eq_right (by omega), String.utf8ByteSize_singleton]
  rw [large, ← String.length_utf8EncodeChar]
  suffices ∀ a ∈ String.utf8EncodeChar c, cost a.toNat = 1 by
    generalize String.utf8EncodeChar c = xs at *
    induction xs <;> simp_all [Nat.add_comm]
  simp only [String.utf8EncodeChar]
  change ¬ c.val.toNat ≤ 127 at small
  rw [ite_eq_right small]
  split <;> [skip; split] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    intro x hx <;> rcases hx with (rfl | rfl | rfl | rfl) <;>
    simp only [cost, UInt8.toNat_ofNat'] <;> rw [ite_eq_right (by omega)]

theorem utf8 (s : String) :
    (s.toByteArray.toList.map (fun b => cost b.toNat)).sum = textBytes s := by
  rw [RustString.bytes]
  obtain ⟨cs, rfl⟩ : ∃ cs, String.ofList cs = s := ⟨_, String.ofList_toList⟩
  simp only [String.toByteArray_ofList, textBytes, String.toList_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.utf8Encode_cons, ByteArray.data_append, List.utf8Encode_singleton]
    simp [List.sum_append, scalar, ih]

private theorem wordValue {n : Nat} (h : UScalar.inBounds .Usize n) :
    (word n).val = n := by rw [word, Std.Usize.ofNatCore_val_eq, Nat.mod_eq_of_lt h]

open json_len.closure.Insts

theorem lookup (b : Std.U8) :
    CoreOpsFunctionFnMutTupleU8Usize.call_mut () b = ok (word (cost b.val), ()) := by
  have hb : b.val < 256 := by scalar_tac
  have conv : (core.convert.num.FromUsizeU8.from b).val = b.val := by
    exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize b (by
      change 8 ≤ System.Platform.numBits
      rcases System.Platform.numBits_eq with h|h <;> omega)
  simp only [CoreOpsFunctionFnMutTupleU8Usize.call_mut, json_len.BYTE_LENGTHS,
    lift, bind_ok, Std.Array.index_usize, Std.Array.getElem?_Usize_eq, conv, Std.Array.make,
    Std.Array.from_val, List.getElem?_map, table ⟨_, hb⟩, Option.map_some]

private noncomputable abbrev mapped :=
  readtext.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    readtext.core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8
    CoreOpsFunctionFnMutTupleU8Usize

def charge (bs : List Std.U8) : Nat := (bs.map (fun b => cost b.val)).sum

private theorem sumFrom (bs : List Std.U8) (n : Std.Usize)
    (bound : UScalar.inBounds .Usize (n.val + charge bs)) :
    Usize.sumFrom mapped ⟨bs, ()⟩ n = ok (word (n.val + charge bs)) := by
  induction bs generalizing n with
  | nil =>
    rw [Usize.sumFrom, loop.eq_def]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next, charge]
    apply UScalar.eq_of_val_eq
    rw [wordValue n.hBounds]
  | cons b bs ih =>
    have he : charge (b :: bs) = cost b.val + charge bs := by simp [charge]
    have hb : UScalar.inBounds .Usize (cost b.val) := by unfold UScalar.inBounds at *; omega
    have next : UScalar.inBounds .Usize (n.val + cost b.val) := by unfold UScalar.inBounds at *; omega
    rw [Usize.sumFrom, loop.eq_def]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next, lookup]
    rw [checkedAdd, wordValue hb, checkedMk next, bind_ok]
    have step := ih (UScalar.ofNatCore _ next) (by rw [UScalar.ofNatCore_val_eq, Nat.add_assoc, ← he]; exact bound)
    rw [UScalar.ofNatCore_val_eq, Nat.add_assoc, ← he] at step
    simpa [Usize.sumFrom, mapped, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next, lookup] using step

theorem sum (bs : List Std.U8) (h : UScalar.inBounds .Usize (charge bs)) :
    Usize.Insts.CoreIterTraitsAccumSumUsize.sum mapped ⟨bs, ()⟩ = ok (word (charge bs)) := by
  simpa [Usize.Insts.CoreIterTraitsAccumSumUsize.sum] using sumFrom bs 0#usize (by simpa using h)

private theorem chargeStr (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    charge (toStr s h).val = textBytes s := by
  rw [← utf8]
  simp only [charge, toStr, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def]
  rfl

theorem jsonLen (s : String) (bound : s.toByteArray.size ≤ Std.U32.max)
    (h : UScalar.inBounds .Usize (textBytes s)) :
    ∃ n, json_len (toStr s bound) = ok n ∧ n.val = textBytes s := by
  refine ⟨word (textBytes s), ?_, wordValue h⟩
  have he := chargeStr s bound
  simpa [json_len, core.str.Str.bytes, core.iter.traits.iterator.Iterator.map.default,
    readtext.core.iter.traits.iterator.Iterator.sum.default, readtext.Usize.Insts.CoreIterTraitsAccumSumUsize,
    he] using sum (toStr s bound).val (he.symm ▸ h)

private theorem strLen (s : String) (bound : s.toByteArray.size ≤ Std.U32.max) :
    (toStr s bound).len.val = s.utf8ByteSize := by
  simp [toStr, Slice.len, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, RustString.bytes]

theorem fitsJson (s : String) (budget : Std.Usize)
    (bound : s.toByteArray.size ≤ Std.U32.max)
    (h : UScalar.inBounds .Usize (textBytes s)) :
    fits_json (toStr s bound) budget = ok (decide (textBytes s ≤ budget.val)) := by
  have len := strLen s bound
  have six : fits_json.MAX_ESCAPE_BYTES = ok 6#usize := by
    rw [fits_json.MAX_ESCAPE_BYTES]
    change UScalar.tryMk .Usize 6 = _
    exact checkedMk (by scalar_tac)
  obtain ⟨n, r, v⟩ := jsonLen s bound h
  obtain ⟨q, div, qv⟩ := UScalar.div_spec budget (y := 6#usize) (by simp)
  have := textBounds s
  simp [fits_json, core.str.Str.len, six, div, len, r, v, qv]
  split_ifs <;> simp_all <;> omega

theorem charLen (c : Char) :
    ∃ n, proto.frame.json_char_len c = ok n ∧ n.val = charBytes c := by
  have replacement : (fun b : UInt8 => byteCosts[b.toNat]?.getD 0) =
      (fun b : UInt8 => cost b.toNat) := by
    funext b
    rw [table ⟨_, b.toNat_lt⟩]
    rfl
  have room : UScalar.inBounds .Usize (charBytes c) := by
    have := (charBounds c).2
    scalar_tac
  rw [proto.frame.json_char_len, replacement, scalar]
  exact ⟨_, checkedMk room, UScalar.ofNatCore_val_eq room⟩

def position (o : Option (Std.Usize × Std.Usize)) := o.map (fun p => (p.1.val, p.2.val))

theorem whole (line : String) (kept start budget : Std.Usize)
    (bound : line.toByteArray.size ≤ Std.U32.max)
    (room : UScalar.inBounds .Usize (kept.val + textBytes line))
    (before : line.utf8ByteSize ≤ start.val) :
    ∃ r, readtext.whole (toStr line bound) kept start budget = ok r ∧
      position r = if kept.val + textBytes line ≤ budget.val
        then some (kept.val + textBytes line, start.val - line.utf8ByteSize) else none := by
  obtain ⟨len, rl, vl⟩ := jsonLen line bound (by unfold UScalar.inBounds at *; omega)
  obtain ⟨off, ro, vo⟩ := checkedDiff start (toStr line bound).len (by rw [strLen]; exact before)
  rw [strLen] at vo
  rw [readtext.whole, rl, bind_ok, checkedAdd, vl, checkedMk room, bind_ok]
  simp [core.str.Str.len, ro, position]
  split_ifs <;> simp [vo] <;> omega

theorem fragment (text line : String) (index : Std.Usize) (ch : Char)
    (kept start budget : Std.Usize)
    (bt : text.toByteArray.size ≤ Std.U32.max) (bl : line.toByteArray.size ≤ Std.U32.max)
    (room : UScalar.inBounds .Usize (kept.val + charBytes ch))
    (before : line.utf8ByteSize ≤ text.utf8ByteSize) (inside : index.val < line.utf8ByteSize) :
    ∃ proceed k p, readtext.fragment (toStr text bt) (toStr line bl) index ch kept start budget =
      ok (proceed, k, p) ∧
      (proceed, k.val, p.val) =
        if kept.val + charBytes ch ≤ budget.val
        then (true, kept.val + charBytes ch, text.utf8ByteSize - line.utf8ByteSize + index.val)
        else (false, kept.val, start.val) := by
  obtain ⟨len, rl, vl⟩ := charLen ch
  obtain ⟨base, rb, vb⟩ := checkedDiff (toStr text bt).len (toStr line bl).len
    (by rw [strLen, strLen]; exact before)
  rw [strLen, strLen] at vb
  have fit : UScalar.inBounds .Usize (base.val + index.val) := by
    rw [String.size_toByteArray] at bt
    scalar_tac
  rw [readtext.fragment, rl, bind_ok, checkedAdd, vl, checkedMk room, bind_ok]
  split
  · rename_i h
    have : budget.val < kept.val + charBytes ch := by scalar_tac
    simp [Nat.not_le.mpr this]
  · rename_i h
    have : kept.val + charBytes ch ≤ budget.val := by scalar_tac
    rw [core.str.Str.len, bind_ok, core.str.Str.len, bind_ok, rb, bind_ok, checkedAdd,
      checkedMk fit, bind_ok]
    simp [this, vb]

theorem exampleBudget :
    fits_json (toStr "é\n") 4#usize = ok true ∧
    fits_json (toStr "é\n") 3#usize = ok false := by
  have room : UScalar.inBounds .Usize (textBytes "é\n") := by
    rw [show textBytes "é\n" = 4 by decide +kernel]
    scalar_tac
  rw [fitsJson _ _ _ room, fitsJson _ _ _ room,
    show textBytes "é\n" = 4 by decide +kernel]
  simp

end ReadCharges

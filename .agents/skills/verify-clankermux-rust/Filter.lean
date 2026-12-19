import Wait
open Aeneas Aeneas.Std Result entry entry.plain vt
namespace Wait

private def afterIntermediate (n : Nat) : Feed × Vt :=
  if n = 0x1b then (.Sequence, .Escape)
  else if 0x20 ≤ n ∧ n < 0x30 then (.Sequence, .Intermediate)
  else if n ∈ [0x18, 0x1a] ∨ 0x30 ≤ n ∧ n ≤ 0x7e then (.Sequence, .Ground)
  else (.Text, .Ground)

private def afterEscape (n : Nat) : Feed × Vt :=
  if n = 0x5b then (.Sequence, .Csi)
  else if n ∈ [0x50, 0x58, 0x5d, 0x5e, 0x5f] then (.Sequence, .ControlString)
  else afterIntermediate n

def vtStep (state : Vt) (b : Std.U8) : Feed × Vt :=
  let n := b.val
  match state with
  | .Ground => if n = 0x1b then (.Escape, .Escape) else (.Text, .Ground)
  | .Escape => afterEscape n
  | .Intermediate => afterIntermediate n
  | .Csi =>
    if n = 0x1b then (.Sequence, .Escape)
    else if n ∈ [9, 10, 13] then (.Text, .Csi)
    else if n ∈ [0x18, 0x1a] ∨ 0x40 ≤ n then (.Sequence, .Ground)
    else (.Sequence, .Csi)
  | .ControlString =>
    if n = 0x1b then (.Sequence, .ControlStringEscape)
    else if n ∈ [7, 0x18, 0x1a] then (.Sequence, .Ground)
    else (.Sequence, .ControlString)
  | .ControlStringEscape =>
    if n = 0x5c then (.Sequence, .Ground) else afterEscape n

private theorem escapeFeed (b : Std.U8) :
    Vt.feed .Escape b = ok (vtStep .Escape b) := by
  rw [Vt.feed.eq_def]
  simp [vtStep, afterEscape, afterIntermediate]
  grind

theorem vtFeed (state : Vt) (b : Std.U8) :
    Vt.feed state b = ok (vtStep state b) := by
  cases state
  case Escape => exact escapeFeed b
  all_goals
    rw [Vt.feed.eq_def]
    simp [vtStep, afterIntermediate, escapeFeed, Vt.feed.ESC]
    grind

def waitKeep (b : Std.U8) : Bool :=
  decide (b.val = 9 ∨ b.val = 10 ∨ (32 ≤ b.val ∧ b.val ≤ 126) ∨ 128 ≤ b.val)

theorem waitPredicate (b : Std.U8) :
    Plain.push.closure.Insts.CoreOpsFunctionFnTupleU8Bool.call () b = ok (waitKeep b) := by
  unfold Plain.push.closure.Insts.CoreOpsFunctionFnTupleU8Bool.call waitKeep
  split
  · rfl
  · rfl
  · rename_i _ h₁ h₂
    have hn : b.val ≠ 10 := fun e => h₁ (UScalar.eq_of_val_eq e)
    have ht : b.val ≠ 9 := fun e => h₂ (UScalar.eq_of_val_eq e)
    have hb : b.val ≤ 255 := by scalar_tac
    simp [hn, ht, hb]
    split_ifs <;> simp <;> omega

section

variable {F : Type} {f : core.ops.function.Fn F Std.U8 Bool} {c : F} {p : Std.U8 → Bool}
  (h : ∀ b, f.call c b = ok (p b))

include h

private theorem foldKeep (xs : List Std.U8) (init : Bool) :
    foldSlice (vt.prefix_len.closure.Insts.CoreOpsFunctionFnMutPairBoolShared0U8Bool f)
      xs init c = ok (init && xs.all p) := by
  induction xs generalizing init with
  | nil => simp [foldSlice]
  | cons x xs ih =>
    simp [foldSlice, vt.prefix_len.closure.Insts.CoreOpsFunctionFnMutPairBoolShared0U8Bool,
      vt.prefix_len.closure.Insts.CoreOpsFunctionFnMutPairBoolShared0U8Bool.call_mut,
      h, ih, Bool.and_assoc]

private theorem prefixTail (s : Slice Std.U8) (i : Std.Usize) :
    ∃ n : Std.Usize, vt.prefix_len_loop1 f s c i = ok n ∧
      n.val = i.val + ((s.val.drop i.val).takeWhile p).length := by
  rw [vt.prefix_len_loop1, loop.eq_def]
  by_cases hl : i.val < s.val.length
  · rw [vt.prefix_len_loop1.body, ite_eq_left (show i < s.len from hl)]
    obtain ⟨j, add, hj⟩ := checkedSum i 1#usize (by scalar_tac) rfl
    simp at hj
    rw [List.drop_eq_getElem_cons hl]
    by_cases hk : p s.val[i.val]
    · obtain ⟨n, run, hn⟩ := prefixTail s j
      rw [vt.prefix_len_loop1] at run
      rw [List.takeWhile_cons_of_pos hk, List.length_cons, ← hj]
      simp [Slice.index_usize, hl, h, hk, add, run]
      omega
    · rw [List.takeWhile_cons_of_neg hk]
      simp [Slice.index_usize, hl, h, hk]
  · rw [vt.prefix_len_loop1.body, ite_eq_right (show ¬ i < s.len from hl)]
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hl)]
termination_by s.val.length - i.val
decreasing_by scalar_tac

private theorem prefixBlocks (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.val.length) :
    ∃ n : Std.Usize, vt.prefix_len_loop0 f s c i = ok n ∧
      n.val + ((s.val.drop n.val).takeWhile p).length =
        i.val + ((s.val.drop i.val).takeWhile p).length := by
  rw [vt.prefix_len_loop0, loop.eq_def, vt.prefix_len_loop0.body,
    Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    ite_eq_left hi, bind_ok, core.slice.Slice.first_chunk]
  split
  · rename_i full
    simp [lift, core.slice.Slice.iter,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold, foldKeep h]
    have len : ∀ a : Std.Array Std.U8 16#usize, a.to_slice.len = 16#usize :=
      fun a => UScalar.eq_of_val_eq a.length_to_slice
    simp only [len]
    split
    · rename_i keep
      simp at full
      obtain ⟨j, add, hj⟩ := checkedSum i 16#usize (by scalar_tac) rfl
      simp at hj
      obtain ⟨n, run, count⟩ := prefixBlocks s j (by omega)
      rw [vt.prefix_len_loop0] at run
      simp [add, run]
      rw [count, ← List.take_append_drop 16 (s.val.drop i.val),
        List.takeWhile_append_of_pos keep, List.length_append, List.drop_drop,
        List.length_take_of_le (by simpa using full), hj, Nat.add_assoc]
    · simp
  · simp
termination_by s.val.length - i.val
decreasing_by simp at *; omega

end

theorem prefixLength {F : Type} (f : core.ops.function.Fn F Std.U8 Bool)
    (s : Slice Std.U8) (c : F) (p : Std.U8 → Bool) (h : ∀ b, f.call c b = ok (p b)) :
    ∃ n : Std.Usize, vt.prefix_len f s c = ok n ∧ n.val = (s.val.takeWhile p).length := by
  obtain ⟨i, blocks, count⟩ := prefixBlocks h s 0#usize (by simp)
  obtain ⟨n, tail, hn⟩ := prefixTail h s i
  refine ⟨n, ?_, ?_⟩
  · rw [vt.prefix_len, blocks, bind_ok, tail]
  · simpa using hn.trans count

end Wait

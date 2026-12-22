import ActivityParts

open Aeneas Aeneas.Std Result sizing
open sizing.activity (Activity ActivityState)
open V2.Client.Activity

namespace ActivityProof

private def observed (actual : Result Bool) : Option Bool :=
  match actual.match with
  | .ok v => some v
  | _ => none

private theorem recovered (r : Result Bool) (b : Bool) (h : observed r = some b) : r = ok b := by
  cases r <;> simp [observed] at h ⊢
  exact h

def functional (n : Nat) := decide (n ∈ [65,66,67,68,69,70,72,80,81,83,90,126])

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem tests (b : Std.U8) :
    test_string b = ok (decide (b.val ∈ [93,80,95])) ∧
    test_ignored b = ok (decide (b.val ∈ [88,92,94])) ∧
    test_functional b = ok (functional b.val) ∧
    test_shorter b = ok (decide (b.val ∈ [49,50])) := by
  have table : ∀ i : Fin 256,
      let x : Std.U8 := ⟨BitVec.ofFin i⟩
      observed (test_string x) = some (decide (i.val ∈ [93,80,95])) ∧
      observed (test_ignored x) = some (decide (i.val ∈ [88,92,94])) ∧
      observed (test_functional x) = some (functional i.val) ∧
      observed (test_shorter x) = some (decide (i.val ∈ [49,50])) := by decide +kernel
  obtain ⟨a,c,d,f⟩ := table b.bv.toFin
  exact ⟨recovered _ _ a,recovered _ _ c,recovered _ _ d,recovered _ _ f⟩

abbrev Chunk := Slice Std.U8

def values (xs : List Std.U8) := xs.map UScalar.val

private theorem eq (x y : Std.U8) : x = y ↔ x.val = y.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem head (s : Chunk) (x y : Std.U8) (tail : List Std.U8) (bytes : s.val = x :: y :: tail) :
    Slice.index_usize s 0#usize = ok x ∧ Slice.index_usize s 1#usize = ok y := by
  simp [Slice.index_usize, bytes]

theorem lengthEq (s : Chunk) (n : Std.Usize) : s.len = n ↔ s.val.length = n.val :=
  ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩

theorem prefixGuards (s : Chunk) (x y : Std.U8) (tail : List Std.U8) (bytes : s.val = x :: y :: tail) :
    check_invalid s = ok (decide (x.val ≠ 27)) ∧
    check_string s = ok (decide (tail = [] ∧ y.val ∈ [93,80,95])) ∧
    check_ignored s = ok (decide (tail = [] ∧ y.val ∈ [88,92,94])) := by
  obtain ⟨first, second⟩ := head s x y tail bytes
  have room : ¬ s.len < 2#usize := by simp [bytes]
  have pair : s.len = 2#usize ↔ tail = [] := by rw [lengthEq]; simp [bytes]
  by_cases exactPair : tail = [] <;> simp [exactPair, bne, check_invalid, check_string, check_ignored, room, pair, first, second, (tests y).1, (tests y).2.1] <;> apply Bool.eq_iff_iff.mpr <;> simp [eq]

theorem singleGuards (s : Chunk) (x y : Std.U8) (tail : List Std.U8) (bytes : s.val = x :: y :: tail) :
    check_mouse s = ok (decide (y.val = 91 ∧ values tail = [77])) ∧
    check_ss3 s = ok (decide (y.val = 79 ∧ tail.length = 1)) := by
  have three : s.len = 3#usize ↔ tail.length = 1 := by rw [lengthEq];simp [bytes]
  rcases tail with _|⟨z,_|⟨a,tail⟩⟩ <;>
    simp [check_mouse,check_ss3,three,values,Slice.index_usize,bytes,eq]
  split_ifs <;> simp_all

theorem pasteGuards (s : Chunk) (x y : Std.U8) (tail : List Std.U8) (bytes : s.val = x :: y :: tail) :
    check_paste s = ok (decide (y.val = 91 ∧ values tail = [50,48,48,126])) ∧
    check_end s = ok (decide (y.val = 91 ∧ values tail = [50,48,49,126])) := by
  have six : s.len = 6#usize ↔ tail.length = 4 := by rw [lengthEq];simp [bytes]
  by_cases h : tail.length = 4
  · obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, tail = [a,b,c,d] := by
      rcases tail with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩ <;> simp at h ⊢
    simp [check_paste,check_end,six,Slice.index_usize,bytes,values,eq]
    split_ifs <;> simp_all
  · have no (a : Nat) : values tail ≠ [50,48,a,126] := fun e => h (by simpa [values] using congrArg List.length e)
    simp [check_paste,check_end,six,h,no]

theorem lastGuards (s : Chunk) (x y z : Std.U8) (ps : List Std.U8) (bytes : s.val = x :: y :: (ps ++ [z])) :
    check_kitty s = ok (decide (y.val = 91 ∧ z.val = 117)) ∧
    check_functional s = ok (decide (y.val = 91) && functional z.val) := by
  have len : s.val.length = ps.length + 3 := by simp [bytes]
  have large : s.len ≥ 3#usize := by scalar_tac
  obtain ⟨i,sub,idx⟩ := checkedDiff s.len 1#usize (by scalar_tac)
  have last : Slice.index_usize s i = ok z := by
    have skip : i.val = (x :: y :: ps).length := by scalar_tac
    rw [show s.val = (x :: y :: ps) ++ [z] from bytes] at len
    simp [Slice.index_usize, show s.val = (x :: y :: ps) ++ [z] from bytes,skip]
  by_cases h : y.val = 91 <;> simp [check_kitty,check_functional, large, (head _ _ _ _ bytes).2,
    sub,last,(tests z).2.2.1,eq,h]

def strip (ps : List Std.U8) := match ps.reverse with
  | b :: a :: _ => decide (a.val = 58 ∧ b.val ∈ [49,50])
  | _ => false

theorem shortGuard (s : Chunk) (x y z : Std.U8) (ps : List Std.U8) (bytes : s.val = x :: y :: (ps ++ [z])) :
    check_shorter s = ok (strip ps) := by
  have len : s.val.length = ps.length + 3 := by simp [bytes]
  have large : s.len ≥ 5#usize ↔ ps.length ≥ 2 := by scalar_tac
  by_cases h : ps.length ≥ 2
  · obtain ⟨front,a,b,rfl⟩ : ∃ front a b, ps = front ++ [a,b] := by
      induction ps using List.reverseRecOn with
      | nil => contradiction
      | append_singleton l b _ =>
        induction l using List.reverseRecOn with
        | nil => simp at h
        | append_singleton p a _ => exact ⟨p,a,b,by simp⟩
    obtain ⟨i,sub,idx⟩ := checkedDiff s.len 3#usize (by scalar_tac)
    obtain ⟨j,sub',idx'⟩ := checkedDiff s.len 2#usize (by scalar_tac)
    let pre := x :: y :: front
    have list : s.val = pre ++ [a,b,z] := by simp [pre,bytes]
    have atA : Slice.index_usize s i = ok a := by
      have skip : i.val = pre.length := by simp [pre]; scalar_tac
      simp [Slice.index_usize, list,skip]
    have atB : Slice.index_usize s j = ok b := by
      have skip : j.val = pre.length + 1 := by simp [pre]; scalar_tac
      simp [Slice.index_usize, list,skip]
    by_cases colon : a.val = 58 <;> simp [check_shorter,large.mpr h,sub,sub',atA,atB,(tests b).2.2.2,strip,eq,colon]
  · rcases ps with _|⟨a,_|⟨b,l⟩⟩ <;> simp_all [check_shorter,strip]

def numeric (xs : List Nat) := xs.all (fun b => b = 59 || (48 ≤ b && b ≤ 57))

private theorem checkAll (xs : List Std.U8) (i : Nat) :
    ∃ n, closing.scanAll Activity.key.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
      xs i () = ok (numeric (values xs), n) := by
  induction xs generalizing i with
  | nil => exact ⟨i,rfl⟩
  | cons a xs ih =>
    obtain ⟨n,rest⟩ := ih (i+1)
    rw [closing.scanAll]
    by_cases digits : 48 ≤ a.val ∧ a.val ≤ 57 <;> by_cases semi : a.val = 59 <;>
      simp [Activity.key.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool,
        Activity.key.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,
        sizing.core.num.U8.is_ascii_digit,numeric,values,eq,digits,semi] at rest ⊢
    all_goals exact ⟨n,rest⟩

theorem cut (s : Chunk) (x y z : Std.U8) (ps : List Std.U8) (bytes : s.val = x :: y :: (ps ++ [z])) :
    check_params s (strip ps) = ok (keyParams (values ps)) := by
  have len : s.val.length = ps.length + 3 := by simp [bytes]
  have stop : ∃ i, (if strip ps then s.len - 3#usize else s.len - 1#usize) = ok i ∧
      i.val = (if strip ps then ps.length else ps.length + 2) ∧ 2 ≤ i.val ∧ i.val ≤ s.val.length := by
    by_cases h : strip ps
    · have large : 2 ≤ ps.length := by
        cases ps with
        | nil => simp [strip] at h
        | cons a xs => cases xs <;> simp [strip] at h ⊢
      obtain ⟨i,sub,next⟩ := checkedDiff s.len 3#usize (by scalar_tac)
      exact ⟨i, by simp [h,sub], by simp [h];scalar_tac, by scalar_tac, by scalar_tac⟩
    · obtain ⟨i,sub,next⟩ := checkedDiff s.len 1#usize (by scalar_tac)
      exact ⟨i, by simp [h,sub], by simp [h];scalar_tac, by scalar_tac, by scalar_tac⟩
  obtain ⟨i,minus,idx,lo,hi⟩ := stop
  have sliced : ∃ params, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := 2#usize, «end» := i} = ok params ∧
      params.val = s.val.slice 2 i.val := by
    simp [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,lo,hi]
  obtain ⟨params,sl,bytes'⟩ := sliced
  obtain ⟨n,all⟩ := checkAll params.val 0
  simp only [check_params,minus,bind_ok,sl]
  simp [core.slice.Slice.iter, sizing.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
    closing.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,all]
  rw [bytes',bytes,idx]
  simp [List.slice]

  clear idx len bytes bytes' minus
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b _ =>
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton front a _ =>
      by_cases colon : a.val = 58
      · by_cases event : b.val ∈ [49,50]
        · simp [strip,values,colon,event,keyParams,numeric]
        · simp [strip,values,colon,event,keyParams,numeric,List.take_append]
      · simp [strip,values,colon,keyParams,numeric,List.take_append]
        rw [List.take_of_length_le (by simp)]
        simp

end ActivityProof

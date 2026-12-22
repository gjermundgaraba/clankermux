import KeyScanProof
import V2.KeyPrefix

open Aeneas Aeneas.Std Result key_scan KeyScanProof
open V2.Client.KeyPrefix

namespace KeyPrefixProof

def backwards (s : Chunk) (i : Std.Usize) :=
  seek (((s.val.take i.val).map U8.bv).reverse)

inductive Found (s : Chunk) (i : Std.Usize) : Option Std.Usize → Prop where
  | absent (h : backwards s i = none) : Found s i none
  | present (j : Std.Usize) (smaller : j.val < i.val) (inside : j.val < s.val.length)
      (h : backwards s i = some (s.val[j.val].bv,i.val-j.val)) : Found s i (some j)

private theorem masked (b : Std.U8) :
    (b &&& 192#u8 != 128#u8) = true ↔ ¬ continuation b.bv := by
  change ((b.bv &&& 192#8) != 128#8) = true ↔ _
  exact (by decide : ∀ x : BitVec 8, (x &&& 192#8 != 128#8) = true ↔ ¬continuation x) b.bv

theorem search (s : Chunk) (i : Std.Usize) (valid : i.val ≤ s.val.length) :
    ∃ found, utf8_tail_loop s i = ok found ∧ Found s i found := by
  rw [utf8_tail_loop]
  by_cases yes : i > 0#usize
  · obtain ⟨k,sub,atByte⟩ := checkedDiff i 1#usize (by scalar_tac)
    have off : i.val = k.val + 1 := by scalar_tac
    have within : k.val < s.val.length := by omega
    have index : Slice.index_usize s k = ok s.val[k.val] := by simp [Slice.index_usize,within]
    have run : backwards s i = seek (s.val[k.val].bv :: ((s.val.take k.val).map U8.bv).reverse) := by
      rw [backwards,off,List.take_succ_eq_append_getElem within]
      simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rw [seek] at run
    simp only [ite_eq_left yes,sub,index,bind_ok,lift,masked]
    by_cases cont : continuation s.val[k.val].bv
    · simp only [cont,↓reduceIte,not_true_eq_false] at run ⊢
      obtain ⟨found,call,same⟩ := search s k (by omega)
      refine ⟨found,call,?_⟩
      cases same with
      | absent h =>
        apply Found.absent
        exact run.trans (by rw [show seek _ = none from h];rfl)
      | present j less ok prev =>
        refine .present j (by omega) ok ?_
        unfold backwards at prev
        rw [run,prev,Option.map_some]
        simp;omega
    · exact ⟨some k,by simp [cont],.present k (by omega) within (by simp [run,cont,off])⟩
  · exact ⟨none,by simp [yes],.absent (by simp [backwards,show i.val = 0 by scalar_tac,seek])⟩
termination_by i.val

private theorem decideWidth (s : Chunk) (b : Std.U8) (j n : Std.Usize)
    (diff : s.len - j = ok n) (len : n.val = s.len.val - j.val)
    (width : Result Std.Usize) (okWidth : ∃ w, width = ok w ∧ w.val = need b.bv) :
    ∃ result, (do
        let w ← width
        let d ← s.len - j
        if d < w then s.len - j else ok 0#usize) = ok result ∧
      result.val = if s.val.length - j.val < need b.bv then s.val.length - j.val else 0 := by
  obtain ⟨w,rfl,same⟩ := okWidth
  simp only [bind_ok,diff]
  split
  · exact ⟨_,rfl,by split <;> scalar_tac⟩
  · exact ⟨_,rfl,by split <;> scalar_tac⟩

theorem withheld (s : Chunk) :
    ∃ n, utf8_tail s = ok n ∧ n.val = hold (s.val.map U8.bv) := by
  obtain ⟨found,run,position⟩ := search s s.len (by simp)
  rw [utf8_tail,run,bind_ok,hold]
  cases position with
  | absent h =>
    simp [backwards] at h
    simp [core.option.Option.filter,entry.core.option.Option.filter,h]
  | present j smaller inside h =>
    simp [backwards] at h
    obtain ⟨n,diff,len⟩ := checkedDiff s.len j smaller.le
    have index : Slice.index_usize s j = ok s.val[j.val] := by simp [Slice.index_usize,inside]
    simp only [core.option.Option.filter,entry.core.option.Option.filter,
      utf8_tail.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once,
      h,bind_ok,diff]
    split
    · simp only [bind_ok,index]
      generalize s.val[j.val] = b
      apply decideWidth s b j n diff len
      split_ifs <;> refine ⟨_,rfl,?_⟩ <;> unfold need <;> split_ifs <;> scalar_tac
    · simp only [bind_ok,ok.injEq,exists_eq_left',need]
      split_ifs <;> scalar_tac

open V2.Client.KeyScan (Width progress)

def EndsAt (s : Chunk) (strings : Bool) (i : Std.Usize) :=
  ∃ pos, complete_prefix_loop s strings i = ok pos ∧
    pos.val = i.val + cut strings ((s.val.drop i.val).map U8.bv)

theorem walk (s : Chunk) (strings : Bool) (i : Std.Usize) : EndsAt s strings i := by
  unfold EndsAt
  rw [complete_prefix_loop]
  by_cases inside : i.val < s.val.length
  · obtain ⟨bytes,read,list⟩ :
        ∃ rest, core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨i⟩ s = ok rest ∧
          rest.val = s.val.drop i.val := by
      simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,inside.le]
    have nonempty : bytes.val.map U8.bv ≠ [] := by simp [list,inside]
    obtain ⟨part,scan,same⟩ := classify bytes strings
    have width := widths strings (bytes.val.map U8.bv) nonempty
    rw [←same,List.length_map,list,List.length_drop] at width
    simp only [ite_eq_left (show i < s.len from inside),
      Slice.index_SliceIndexRangeFromUsizeSliceInst,read,bind_ok,scan,←list]
    rw [cut]
    rw [dite_eq_right nonempty]
    cases part <;> dsimp only <;> split <;> rename_i span <;> rw [←same] at span <;> cases span
    · rename_i n
      simp only [Width,view] at width
      obtain ⟨j,add,next⟩ := checkedSum i n (by scalar_tac) rfl
      have later := walk s strings j
      obtain ⟨pos,call,endAt⟩ := later
      refine ⟨pos,by simp [add,call],?_⟩
      rw [endAt,next,← List.drop_drop,←list]
      simp [Nat.add_assoc]
    · rename_i n
      simp only [Width,view] at width
      obtain ⟨j,add,next⟩ := checkedSum i n (by scalar_tac) rfl
      obtain ⟨chunk,slice,taken⟩ :
          ∃ unit, core.slice.index.SliceIndexRangeUsizeSlice.index ⟨i,j⟩ s = ok unit ∧
            unit.val = bytes.val.take n.val := by
        simp [core.slice.index.SliceIndexRangeUsizeSlice.index,next,list,List.slice,
          show i.val + n.val ≤ s.val.length by omega]
      obtain ⟨tail,held,kept⟩ := withheld chunk
      have enough := (bounded (chunk.val.map U8.bv)).1
      have fits : tail.val ≤ n.val := by
        rw [kept]
        simp only [List.length_map,taken,List.length_take] at enough
        rw [taken]
        omega
      obtain ⟨ready,sub,len⟩ := checkedDiff n tail fits
      obtain ⟨k,accepted,pos⟩ := checkedSum i ready (by scalar_tac) rfl
      simp only [bind_ok,add,Slice.index_SliceIndexRangeUsizeSliceInst,slice,held,sub,accepted]
      rw [←List.map_take,←taken,←kept]
      by_cases zero : tail.val = 0
      · obtain ⟨finish,call,endAt⟩ := walk s strings k
        refine ⟨finish,by simpa [zero] using call,?_⟩
        rw [endAt,show k.val = i.val + n.val by omega,←List.drop_drop,←list]
        simp [zero,Nat.add_assoc]
      · exact ⟨k,by simp [show 0 < tail.val by omega],by simp [zero,pos,len]⟩
    · exact ⟨i,rfl,by simp⟩
  · simp [inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val)]
    rw [cut]
    simp
termination_by s.val.length - i.val
decreasing_by all_goals simp only [view,Width] at width; omega

theorem complete (s : Chunk) (strings : Bool) :
    ∃ n, complete_prefix s strings = ok n ∧ n.val = cut strings (s.val.map U8.bv) ∧
      n.val ≤ s.val.length := by
  obtain ⟨n,call,endAt⟩ := walk s strings 0#usize
  simp at endAt
  exact ⟨n,call,endAt,by simpa [endAt] using fits strings (s.val.map U8.bv)⟩

end KeyPrefixProof

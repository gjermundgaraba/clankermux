import Proof
import V2.KeyScan
import KeyScan.Funs

open Aeneas Aeneas.Std Result key_scan
open V2.Client.KeyScan

namespace KeyScanProof

def view : KeySpan → Span
  | .Plain n => .plain n.val
  | .Sequence n => .sequence n.val
  | .Incomplete => .incomplete

def Reads (result : Result KeySpan) (span : Span) :=
  ∃ part, result = ok part ∧ view part = span

abbrev Chunk := Slice Std.U8

theorem begins (s : Chunk) (i : Std.Usize) (inside : i.val < s.val.length) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      s.val.drop i.val = s.val[i.val] :: s.val.drop j.val := by
  obtain ⟨j,add,next⟩ := checkedSum i 1#usize (by scalar_tac) rfl
  simp at next
  exact ⟨j,add,next,by rw [next, List.drop_eq_getElem_cons inside]⟩

theorem csiLoop (s : Chunk) (i : Std.Usize) :
    Reads (scan_loop0 s i) (csi i.val ((s.val.drop i.val).map U8.bv)) := by
  rw [scan_loop0]
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,add,next,bytes⟩ := begins s i inside
    have later := csiLoop s j
    let b := s.val[i.val]
    rw [bytes, List.map_cons, csi]
    have index : Slice.index_usize s i = ok b := by simp [Slice.index_usize, inside, b]
    simp only [ite_eq_left (show i < s.len from inside),index, bind_ok, add]
    split_ifs <;> first
      | exact ⟨_,rfl,rfl⟩
      | exact ⟨_,rfl,congrArg Span.sequence next⟩
      | exact next ▸ later
      | scalar_tac
  · simp [Reads, inside, List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val), csi, view]
termination_by s.val.length - i.val

private def loops := [scan_loop1,scan_loop2,scan_loop3,scan_loop4,scan_loop5]

theorem stringLoop (s : Chunk) (kind : Std.U8) (i : Std.Usize)
    (run) (member : run ∈ loops) :
    Reads (run s kind i)
      (control (decide (kind.val = 93)) i.val ((s.val.drop i.val).map U8.bv)) := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,add,next,bytes⟩ := begins s i inside
    have later := stringLoop s kind j run member
    have index : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize,inside]
    simp [loops] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    all_goals first | rw [scan_loop1] | rw [scan_loop2] | rw [scan_loop3] | rw [scan_loop4] | rw [scan_loop5]
    all_goals
      rw [bytes,List.map_cons,V2.Client.KeyScan.control.eq_def]
      simp only [ite_eq_left (show i < s.len from inside),index, bind_ok, add]
      generalize s.val[i.val] = b
      split
      · split
        · subst kind
          exact ⟨.Sequence j,rfl,congrArg Span.sequence next⟩
        · rename_i ne
          have notOsc : kind.val ≠ 93 := fun h => ne (UScalar.eq_of_val_eq h)
          simpa [next,notOsc] using later
      · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s j =
            ok (s.val.drop j.val).head? := by
          change ok s.val[j.val]? = _
          rw [List.head?_drop]
        rw [get]
        cases tail : s.val.drop j.val with
        | nil => exact ⟨.Incomplete,by simp,rfl⟩
        | cons d ds =>
          have room := congrArg List.length tail
          simp at room
          obtain ⟨k,more,sum⟩ := checkedSum i 2#usize (by scalar_tac) rfl
          simp at sum
          simp only [List.head?_cons, List.map_cons, bind_ok, more]
          split
          · exact ⟨.Sequence k,rfl,congrArg Span.sequence sum⟩
          · rename_i ne
            have bad : d.val ≠ 92 := fun h => ne (UScalar.eq_of_val_eq h)
            exact ⟨.Sequence i,rfl,by simp [view,bad]⟩
      · rename_i noBel noEsc
        have h7 : b.val ≠ 7 := fun h => noBel (UScalar.eq_of_val_eq h)
        have h27 : b.val ≠ 27 := fun h => noEsc (UScalar.eq_of_val_eq h)
        simpa [next,h7,h27] using later
  · simp [loops] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;>
      (first | rw [scan_loop1] | rw [scan_loop2] | rw [scan_loop3] | rw [scan_loop4] | rw [scan_loop5]) <;>
      simp [Reads,inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val),V2.Client.KeyScan.control,view]
termination_by s.val.length - i.val

private abbrev test := key_scan.scan.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool

private theorem locate (xs : List Std.U8) :
    ∃ pos rest, recent.locate test xs () = ok (pos,rest) ∧
      pos.getD xs.length = ((xs.map U8.bv).takeWhile (fun b => b.toNat != 27)).length := by
  induction xs with
  | nil => exact ⟨none,[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨pos,rest,called,len⟩ := ih
    by_cases esc : x = 27#u8
    · subst x
      exact ⟨some 0,xs,by simp [recent.locate,test,key_scan.scan.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,ESC],rfl⟩
    · have ne : x.bv.toNat ≠ 27 := fun eq => esc (UScalar.eq_of_val_eq eq)
      refine ⟨pos.map (· + 1),rest,?_,?_⟩
      · simp [recent.locate,test,key_scan.scan.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,ESC,esc,called]
      · cases pos <;> simp_all

theorem plain (s : Chunk) :
    ∃ n rest, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      test ⟨s,0⟩ () = ok (n,rest) ∧
      (core.option.Option.unwrap_or n s.len).val =
        ((s.val.map U8.bv).takeWhile (fun b => b.toNat != 27)).length := by
  obtain ⟨pos,rest,called,len⟩ := locate s.val
  cases pos with
  | none =>
    exact ⟨none,⟨s,s.val.length-rest.length⟩,by simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
      called],by simpa [core.option.Option.unwrap_or] using len⟩
  | some n =>
    have bound := (List.takeWhile_sublist (l := s.val.map U8.bv) (fun b => b.toNat != 27)).length_le
    simp at len bound
    have fits : UScalar.inBounds .Usize n := by scalar_tac
    refine ⟨some (UScalar.ofNatCore n fits),⟨s,s.val.length-rest.length⟩,?_,?_⟩
    · simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,called,checkedMk fits]
    · simp [core.option.Option.unwrap_or,len]

theorem classify (s : Chunk) (strings : Bool) :
    Reads (key_scan.scan s strings) (V2.Client.KeyScan.scan strings (s.val.map U8.bv)) := by
  rw [key_scan.scan]
  have first : key_scan.core.slice.Slice.first s = ok s.val.head? := rfl
  rw [first]
  cases bytes : s.val with
  | nil => simp [Reads,view,V2.Client.KeyScan.scan]
  | cons b xs =>
    simp only [List.head?_cons,bind_ok,List.map_cons,V2.Client.KeyScan.scan.eq_def]
    by_cases esc : b = 27#u8
    · subst b
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s 1#usize =
          ok xs.head? := by
        change ok s.val[1]? = _
        rw [bytes]; cases xs <;> rfl
      simp [ESC,get]
      cases xs with
      | nil => exact ⟨.Incomplete,rfl,rfl⟩
      | cons k tail =>
        have dropped : s.val.drop (2#usize).val = tail := by rw [bytes];rfl
        simp only [List.head?_cons,List.map_cons]
        split
        · rw [← dropped]; exact csiLoop s 2#usize
        case h_7 =>
          cases tail <;> simp [escape,Reads,view,bytes]
        case h_8 =>
          rename_i a b c d e f g
          have miss : k.val ≠ 91 ∧ k.val ≠ 93 ∧ k.val ≠ 80 ∧ k.val ≠ 88 ∧
              k.val ≠ 94 ∧ k.val ≠ 95 ∧ k.val ≠ 79 := by
            exact ⟨fun h => a (UScalar.eq_of_val_eq h),fun h => b (UScalar.eq_of_val_eq h),
              fun h => c (UScalar.eq_of_val_eq h),fun h => d (UScalar.eq_of_val_eq h),
              fun h => e (UScalar.eq_of_val_eq h),fun h => f (UScalar.eq_of_val_eq h),
              fun h => g (UScalar.eq_of_val_eq h)⟩
          simp [escape,Reads,view]
          split_ifs <;> grind
        all_goals
          cases strings
          · exact ⟨.Sequence 2#usize,rfl,rfl⟩
          · simp only [↓reduceIte]
            rw [← dropped]
            apply stringLoop
            simp [loops]
    · have ne : b.val ≠ 27 := fun h => esc (UScalar.eq_of_val_eq h)
      obtain ⟨n,rest,ran,len⟩ := plain s
      rw [bytes,List.map_cons] at len
      simp [ne] at len
      simp [ESC,esc,ne,core.slice.Slice.iter,ran,Reads,view,lift,len,Nat.add_comm]

end KeyScanProof

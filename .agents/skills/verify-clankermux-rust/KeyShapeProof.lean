import KeyScanJoin
import KeyShape.Funs
import V2.KeyShape

open Aeneas Aeneas.Std Result key_shape
open V2.Client.KeyShape KeyScanProof
open alloc.vec

namespace KeyShapeProof
abbrev Bytes := Vec Std.U8

def Appends (acc : Bytes) (call : Result Bytes) (xs : V2.WireBytes) :=
  ∃ out, call = ok out ∧ out.val.map U8.bv = acc.val.map U8.bv ++ xs

private theorem withinBounds (x lo hi : Std.U8) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
      core.cmp.PartialOrdU8 ⟨lo,hi,false⟩ x =
    ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  simp [core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdU8.le]
  split <;> simp_all

private theorem step (s : Chunk) (acc : Bytes) (i : Std.Usize) (size : acc.val.length ≤ i.val)
    (inside : i.val < s.val.length) :
    ∃ (j : Std.Usize) (out : Bytes), i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      s.val.drop i.val = s.val[i.val] :: s.val.drop j.val ∧
      Slice.index_usize s i = ok s.val[i.val] ∧ Vec.push acc s.val[i.val] = ok out ∧
      out.val = acc.val ++ [s.val[i.val]] := by
  obtain ⟨j,add,next,bytes⟩ := begins s i inside
  obtain ⟨out,push,done⟩ := specResult (Vec.push_spec acc s.val[i.val] (by scalar_tac))
  exact ⟨j,out,add,next,bytes,by simp [Slice.index_usize,inside],push,done⟩

theorem intermediates (s : Chunk) (acc : Bytes) (i : Std.Usize) (size : acc.val.length ≤ i.val) :
    Appends acc (middle_loop s acc i) (((s.val.drop i.val).map U8.bv).filter intermediate) := by
  rw [middle_loop]
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,out,add,next,bytes,index,push,items⟩ := step s acc i size inside
    simp only [ite_eq_left (show i < s.len from inside),index,bind_ok,add,bytes,
      core.ops.range.RangeInclusive.new,List.map_cons,List.filter_cons]
    rw [withinBounds,bind_ok]
    change Appends acc (if intermediate s.val[i.val].bv then _ else _) _
    split
    · obtain ⟨more,call,kept⟩ := intermediates s out j (by simp [items,next]; omega)
      exact ⟨more,by simp [push,call],by simp [kept,items]⟩
    · exact intermediates s acc j (by omega)
  · simp [Appends,inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val)]
termination_by s.val.length - i.val

theorem number (s : Chunk) (acc : Bytes) (i : Std.Usize) (size : acc.val.length ≤ i.val) :
    Appends acc (shape_loop0 s acc i) (((s.val.drop i.val).map U8.bv).takeWhile digit) := by
  rw [shape_loop0]
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,out,add,next,bytes,index,push,items⟩ := step s acc i size inside
    simp only [ite_eq_left (show i < s.len from inside),index,bind_ok,add,bytes,
      core.num.U8.is_ascii_digit,List.map_cons,List.takeWhile_cons]
    change Appends acc (if digit s.val[i.val].bv then _ else _) _
    split
    · obtain ⟨more,call,kept⟩ := number s out j (by simp [items,next]; omega)
      exact ⟨more,by simp [push,call],by simp [kept,items]⟩
    · exact ⟨_,rfl,by simp⟩
  · simp [Appends,inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val)]
termination_by s.val.length - i.val

theorem skip (s : Chunk) (i : Std.Usize) :
    ∃ j, shape_loop1 s i = ok j ∧
      (s.val.drop j.val).map U8.bv = ((s.val.drop i.val).map U8.bv).dropWhile digit := by
  rw [shape_loop1]
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,add,next,bytes⟩ := begins s i inside
    have index : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize,inside]
    simp only [ite_eq_left (show i < s.len from inside),index,bind_ok,add,bytes,
      core.num.U8.is_ascii_digit,List.map_cons,List.dropWhile_cons]
    by_cases isDigit : digit s.val[i.val].bv = true
    · simp only [ite_eq_left isDigit,ite_eq_left (show decide (48 ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ 57) = true from isDigit)]
      exact skip s j
    · simp only [ite_eq_right isDigit,ite_eq_right (show ¬decide (48 ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ 57) = true from isDigit)]
      exact ⟨_,rfl,by rw [bytes,List.map_cons]⟩
  · simp [inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val)]
    omega
termination_by s.val.length - i.val

theorem tag (s : Chunk) (acc : Bytes) (i : Std.Usize) (size : acc.val.length ≤ i.val) :
    Appends acc (shape_loop2 s acc i) (V2.Client.KeyShape.code ((s.val.drop i.val).map U8.bv)) := by
  rw [shape_loop2]
  by_cases inside : i.val < s.val.length
  · obtain ⟨j,out,add,next,bytes,index,push,items⟩ := step s acc i size inside
    simp only [ite_eq_left (show i < s.len from inside),index,bind_ok,add,bytes,push,
      core.ops.range.RangeInclusive.new,withinBounds,List.map_cons, V2.Client.KeyShape.code]
    simp only [decide_eq_true_eq]
    by_cases done : 64 ≤ s.val[i.val].bv.toNat ∧ s.val[i.val].bv.toNat ≤ 126
    · simp only [ite_eq_left done,ite_eq_left (show (64#u8).val ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ (126#u8).val from done)]
      exact ⟨_,rfl,by simp [items]⟩
    · simp only [ite_eq_right done,ite_eq_right (show ¬((64#u8).val ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ (126#u8).val) from done)]
      obtain ⟨more,call,kept⟩ := tag s out j (by simp [items,next]; omega)
      exact ⟨more,call,by simp [kept,items]⟩
  · simp [Appends,inside,List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val),V2.Client.KeyShape.code]
termination_by s.val.length - i.val

def response : Signature → outer.vt.Shape
  | .Csi q middle last => .Csi q middle last
  | .Osc n => .Osc n
  | .Dcs xs => .Dcs xs
  | .Apc k => .Apc k

private theorem privateByte (x : Option Std.U8) :
    key_shape.core.option.Option.filter
      shape.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool x () =
    ok (x.filter (flag ∘ U8.bv)) := by
  cases x with
  | none => rfl
  | some b =>
    simp only [key_shape.core.option.Option.filter,entry.core.option.Option.filter,
      shape.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once,
      core.ops.range.RangeInclusive.new,withinBounds,bind_ok]
    simp [Option.filter,flag,apply_ite]

theorem recognizeShape (s : Chunk) :
    ∃ q, shape s = ok q ∧ (q.map response).map OuterProof.signature = recognize (s.val.map U8.bv) := by
  rw [shape]
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s 1#usize = ok s.val[1]? := rfl
  rw [get]
  match bytes : s.val with
  | [] => simp [recognize,core.option.Option.Insts.CoreOpsTry_traitTry.branch,entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | [_] => simp [recognize,core.option.Option.Insts.CoreOpsTry_traitTry.branch,entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | x::k::xs =>
    have dropped : s.val.drop (2#usize).val = xs := by rw [bytes];rfl
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,bind_ok,List.map_cons,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    split
    · have len : (2#usize).val ≤ s.val.length := by simp [bytes]
      obtain ⟨tail,read,rest⟩ : ∃ t, core.slice.index.SliceIndexRangeFromUsizeSlice.index
          ⟨2#usize⟩ s = ok t ∧ t.val = xs := by
        simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,bytes]
      simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,read,bind_ok,core.slice.Slice.split_last]
      cases last : tail.val.getLast? with
      | none => simp [last,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,recognize,csi,← rest]
      | some b =>
        let body := Slice.from tail.val.dropLast (by simp;scalar_tac)
        obtain ⟨more,call,kept⟩ := intermediates body (Vec.new _) 0#usize (by simp)
        dsimp [body] at call kept
        simp [entry.core.slice.Slice.first,middle,call,privateByte,key_shape.core.slice.Slice.first,core.option.OptionShared0T.copied,
          response,OuterProof.signature,kept,recognize,csi,←rest,last]
        rw [← List.map_dropLast,List.head?_map]
        cases tail.val.dropLast.head? <;> simp [Option.filter,apply_ite]
    · obtain ⟨more,call,kept⟩ := number s (Vec.new _) 2#usize (by simp)
      exact ⟨some (.Osc more),by simp [call],by simp [recognize,OuterProof.signature,response,kept,bytes]⟩
    · obtain ⟨j,call,skipped⟩ := skip s 2#usize
      obtain ⟨more,pushed,kept⟩ := tag s (Vec.new _) j (by simp)
      exact ⟨some (.Dcs more),by simp [call,pushed],by
        simp only [skipped,dropped] at kept
        simp [recognize,OuterProof.signature,response,kept]⟩
    · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s 2#usize =
          ok xs.head? := by
        change ok s.val[2]? = _
        rw [bytes];cases xs <;> rfl
      exact ⟨some (.Apc xs.head?),by simp [get,core.option.OptionShared0T.copied],
        by simp [recognize,OuterProof.signature,response]⟩
    · rename_i a b c d
      have miss : k.val ≠ 91 ∧ k.val ≠ 93 ∧ k.val ≠ 80 ∧ k.val ≠ 95 :=
        ⟨fun h => a (UScalar.eq_of_val_eq h),fun h => b (UScalar.eq_of_val_eq h),
          fun h => c (UScalar.eq_of_val_eq h),fun h => d (UScalar.eq_of_val_eq h)⟩
      exact ⟨none,rfl,by simp [recognize,miss]⟩

noncomputable def classifyBytes (xs : List Std.U8) : Option outer.vt.Shape :=
  if h : xs.length ≤ Std.Usize.max then (recognizeShape (Slice.from xs h)).choose.map response
  else none

theorem observed (xs : V2.WireBytes) (bound : xs.length ≤ Std.Usize.max) :
    project classifyBytes xs = recognize xs := by
  let bytes := xs.map (fun b => (⟨b⟩ : Std.U8))
  have fit : bytes.length ≤ Std.Usize.max := by simpa [bytes]
  have same := (recognizeShape (Slice.from bytes fit)).choose_spec.2
  unfold project classifyBytes
  rw [dite_eq_left fit,same]
  simp [bytes,Function.comp_def]

open V2.Client.KeyScan V2.Client.Outer

theorem partition {mode xs units} (bound : List.length xs ≤ Std.Usize.max)
    (parts : Units (project classifyBytes) mode xs units) :
    Units recognize mode xs units := by
  induction parts with
  | done => exact .done
  | tail stop => exact .tail stop
  | plain h pos _ ih => exact .plain h pos (ih (by simp;omega))
  | sequence h _ ih =>
    rw [observed _ (by simp;omega)]
    exact .sequence h (ih (by simp;omega))

open outer

theorem filtering (s : Expect) (data : Chunk) (now : Nat) (time : Nat → Nat)
    (room : s.expected.items.length ≤ Std.Usize.max) :
    ∃ units bytes next,
      Units recognize (strings (live now (OuterProof.pending s))) (data.val.map U8.bv) units ∧
      Expect.filter s data (sensor classifyBytes time) now = ok (bytes,next) ∧
      next.passthrough = s.passthrough ∧
      (OuterProof.pending next,bytes.val.map U8.bv) =
        filter (live now (OuterProof.pending s)) [] units := by
  obtain ⟨units,bytes,next,parts,done⟩ := filterInput s data classifyBytes time now room
  exact ⟨units,bytes,next,partition (by simp) parts,done⟩

theorem arming (s : Expect) (data : Chunk) (time : Nat → Nat) :
    ∃ units next, Units recognize true (data.val.map U8.bv) units ∧
      Expect.write_pty s data (sensor classifyBytes time) = ok next ∧
      next.passthrough = s.passthrough ∧
      OuterProof.pending next =
        if s.passthrough then remember time 0 (OuterProof.pending s) units else OuterProof.pending s := by
  obtain ⟨units,next,parts,done⟩ := learned s data classifyBytes time
  exact ⟨units,next,partition (by simp) parts,done⟩

theorem cursor (now : Nat) :
    let src := sensor classifyBytes (fun _ => now)
    ∃ armed, Expect.write_pty ⟨true,⟨[],0⟩⟩ cursorReport src = ok armed ∧
      OuterProof.pending armed = [(.csi none [] 82,now)] ∧
      ∀ age, ∃ bytes next, Expect.filter armed cursorReport src (now + age) = ok (bytes,next) ∧
        OuterProof.pending next = [] ∧
        bytes.val.map U8.bv = if age < 2000000000 then [] else cursorReport.val.map U8.bv := by
  exact cursorAnswer classifyBytes now cursorReport rfl
    (by rw [observed _ (by simp)]; rfl) (by rw [observed _ (by simp)]; rfl)

private def engineReport : Chunk :=
  Slice.from [27#u8,91#u8,49#u8,48#u8,59#u8,53#u8,82#u8] (by scalar_tac)

theorem typedFirst :
    let src := sensor classifyBytes (fun _ => 0)
    ∃ armed swallowed spent forwarded final,
      Expect.write_pty ⟨true,⟨[],0⟩⟩ engineReport src = ok armed ∧
      Expect.filter armed cursorReport src 251000000 = ok (swallowed,spent) ∧
      swallowed.val = [] ∧ OuterProof.pending spent = [] ∧
      Expect.filter spent engineReport src 752000000 = ok (forwarded,final) ∧
      forwarded.val = engineReport.val := by
  obtain ⟨armed,call,_,atAge⟩ := cursorAnswer classifyBytes 0 engineReport rfl
    (by rw [observed _ (by simp)]; rfl) (by rw [observed _ (by simp)]; rfl)
  obtain ⟨swallowed,spent,early,empty,none⟩ := atAge 251000000
  obtain ⟨forwarded,late,same⟩ := OuterProof.bypass spent engineReport (sensor classifyBytes (fun _ => 0))
    752000000 (by rw [empty]; rfl)
  exact ⟨armed,swallowed,spent,forwarded,_,call,early,by simpa using none,empty,late,same⟩

end KeyShapeProof

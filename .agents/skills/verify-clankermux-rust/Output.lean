import Protocol
import V2.Output

open Aeneas Aeneas.Std Result proto proto.frame

theorem writeOffset (x : BitVec 64) : x.toLEBytes = V2.offsetBytes x := by
  simp [BitVec.toLEBytes, V2.offsetBytes]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp (disch := omega) [BitVec.getElem_extractLsb', ← Nat.add_assoc]

theorem readOffset (a b c d e f g h : Std.U8) :
    (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv]).setWidth 64 =
      h.bv ++ g.bv ++ f.bv ++ e.bv ++ d.bv ++ c.bv ++ b.bv ++ a.bv := by
  rw [← V2.offsetInverse, ← writeOffset, BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

def outputView (x : Std.U64 × Slice Std.U8) := (x.1.bv, x.2.val.map U8.bv)

theorem parseOutputV2 (payload : Slice Std.U8) :
    ∃ r, parse_output payload = ok r ∧ r.map outputView = V2.parseOutput (payload.val.map U8.bv) := by
  refine ⟨_, parseOutput payload, ?_⟩
  split
  · exact (V2.shortOutput _ (by simp [V2.outputOffsetLen]; assumption)).symm
  · rename_i size
    let a := Std.Array.from (n := 8#usize) (payload.val.take 8)
      (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt size)])
    have eq : V2.parseOutput (a.val.map U8.bv ++ (payload.val.drop 8).map U8.bv) =
        some ((BitVec.fromLEBytes (a.val.map U8.bv)).cast (by simp), (payload.val.drop 8).map U8.bv) := by
      generalize a = b
      obtain ⟨_ | ⟨tag, _⟩⟩ := b
      casesm* Data.ListN.ListN _ _
      simp [Std.Array.val, Data.ListN.ListN.toList, V2.parseOutput]
      exact (readOffset ..).symm
    rw [← List.map_append, show a.val ++ payload.val.drop 8 = payload.val by simp [a]] at eq
    rw [eq]
    simp only [Option.map_some, outputView, Slice.drop]
    congr 2
    simp

private theorem borrowSlices (a b : Slice Std.U8) :
    [a, b].mapM Shared0T.Insts.CoreBorrowBorrow.borrow = ok [a, b] := by
  simp only [List.mapM_cons, List.mapM_nil, Shared0T.Insts.CoreBorrowBorrow.borrow,
    bind_tc_eq, pure_tc_eq, bind_ok]

theorem encodeOutputV2 (offset : Std.U64) (body : Slice Std.U8)
    (fits : 8 + body.length ≤ Std.Usize.max) :
    ∃ v, encode_output offset body = ok v ∧
      v.val.map U8.bv = V2.offsetBytes offset.bv ++ body.val.map U8.bv := by
  simp only [encode_output, lift, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    proto.alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat,
    core.slice.index.Slice.index, bind_ok]
  have head (a : Std.Array Std.U8 8#usize) :
      (Std.Array.make 2#usize [a.to_slice, body]).to_slice.val = [a.to_slice, body] := by simp
  simp only [head, borrowSlices, bind_ok, cloneBytes]
  have e : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  simp [fits]
  simp [core.num.U64.to_le_bytes, List.map_map, e, writeOffset]

theorem outputRoundTrip (offset : Std.U64) (body : Slice Std.U8)
    (fits : 8 + body.length ≤ Std.Usize.max) :
    ∃ v, encode_output offset body = ok v ∧
      v.val.map U8.bv = V2.offsetBytes offset.bv ++ body.val.map U8.bv ∧
      parse_output v.slice = ok (some (offset, body)) := by
  obtain ⟨v, call, bytes⟩ := encodeOutputV2 offset body fits
  obtain ⟨r, parsed, same⟩ := parseOutputV2 v.slice
  change r.map outputView = V2.parseOutput (v.val.map U8.bv) at same
  rw [bytes, V2.offsetRoundTrip] at same
  refine ⟨v, call, bytes, ?_⟩
  cases r with
  | none => cases same
  | some pair =>
    rcases pair with ⟨o, b⟩
    simp [outputView] at same
    have one : o = offset := by cases o; cases offset; exact congrArg UScalar.mk same.1
    have two : b = body := by
      apply Slice.ext
      have f : (@UScalar.mk UScalarTy.U8 ∘ U8.bv) = id := rfl
      simpa [List.map_map, f] using congrArg (List.map (@UScalar.mk UScalarTy.U8)) same.2
    exact one ▸ two ▸ parsed

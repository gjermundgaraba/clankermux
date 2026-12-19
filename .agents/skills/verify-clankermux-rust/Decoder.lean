import Protocol
open Aeneas Aeneas.Std Result proto.frame

def unread (d : FrameDecoder) := d.buf.val.drop d.pos.val

def Buffered (d : FrameDecoder) (xs : List Std.U8) :=
  d.pos.val ≤ d.buf.val.length ∧ unread d = xs

def Waiting (d : FrameDecoder) (m : Std.U64) (xs : List Std.U8) :=
  ∃ e, d.next_frame m = ok (.Ok none, e) ∧ e.pos.val = 0 ∧ e.buf.val = xs

def Delivered (d : FrameDecoder) (m : Std.U64) (h : Header) (body tail : List Std.U8) :=
  ∃ v e, d.next_frame m = ok (.Ok (some (h, v)), e) ∧ v.val = body ∧
    e.buf = d.buf ∧ e.pos.val = d.pos.val + 10 + body.length ∧ Buffered e tail

private theorem compacted {d xs} (b : Buffered d xs) :
    ∃ e, d.compact = ok e ∧ e.pos.val = 0 ∧ e.buf.val = xs := by
  obtain ⟨bound, rfl⟩ := b
  simp [FrameDecoder.compact, alloc.vec.Vec.drain,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, bound, unread]
  simp [alloc.vec.Vec.val]

private theorem specResult {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ x, r = ok x ∧ p x := by
  cases r <;> simp_all

private theorem cloneBytes (xs : List Std.U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) xs = ok ⟨xs, rfl⟩ := by
  obtain ⟨copy, clone, same, _⟩ := specResult
    (List.clone_spec (clone := liftFun1 core.clone.impls.CloneU8.clone) (l := xs) (by intros; rfl))
  rw [clone]; exact congrArg ok (Subtype.ext same)

theorem pushBytes {d xs} (b : Buffered d xs) (bytes : Slice Std.U8)
    (room : UScalar.inBounds .Usize (d.buf.val.length + bytes.val.length)) :
    ∃ e, d.push bytes = ok e ∧ e.pos = d.pos ∧ e.buf.val = d.buf.val ++ bytes.val ∧
      Buffered e (xs ++ bytes.val) := by
  obtain ⟨bound, rfl⟩ := b
  have fits : d.buf.val.length + bytes.val.length ≤ Usize.max := by scalar_tac
  simp [FrameDecoder.push, alloc.vec.Vec.extend_from_slice, fits, cloneBytes, Buffered, unread,
    List.drop_append_of_le_length bound]
  exact Nat.le_add_right_of_le bound

theorem needHeader {d xs} (b : Buffered d xs) (m : Std.U64)
    (room : UScalar.inBounds .Usize (d.pos.val + 10)) (short : xs.length < 10) :
    Waiting d m xs := by
  obtain ⟨e, compact, zero, buf⟩ := compacted b
  refine ⟨e, ?_, zero, buf⟩
  rw [← b.2, unread, List.length_drop] at short
  have outside : ¬d.pos.val + 10 ≤ d.buf.val.length := by omega
  obtain ⟨i, add, pos⟩ := specResult (UScalar.add_spec (x := d.pos) (y := 10#usize) (by scalar_tac))
  simp [FrameDecoder.next_frame, HEADER_LEN, add, pos, alloc.vec.Vec.deref,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get, outside, compact]

private theorem fullHeader {d} {a : Std.Array Std.U8 10#usize} {xs : List Std.U8}
    (b : Buffered d (a.val ++ xs)) :
    ∃ i, d.pos + HEADER_LEN = ok i ∧ i.val = d.pos.val + 10 ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        d.buf.deref ⟨d.pos, i⟩ = ok (some a.to_slice) ∧
      d.buf.val.length = i.val + xs.length ∧ d.buf.val.drop i.val = xs := by
  obtain ⟨bound, bytes⟩ := b
  unfold unread at bytes
  have size := congrArg List.length bytes
  simp at size
  obtain ⟨i, add, pos⟩ := specResult (UScalar.add_spec (x := d.pos) (y := HEADER_LEN)
    (by simp [HEADER_LEN]; scalar_tac))
  simp [HEADER_LEN] at pos
  refine ⟨i, add, pos, ?_, by omega, ?_⟩
  · have room : d.pos.val + 10 ≤ d.buf.val.length := by omega
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      alloc.vec.Vec.deref, room, pos]
    apply Slice.ext
    simp [List.slice, bytes]
  · simp [pos, ← List.drop_drop, bytes]

theorem headerError {d} (a : Std.Array Std.U8 10#usize) (xs : List Std.U8)
    (b : Buffered d (a.val ++ xs)) (m : Std.U64) {err} (bad : expectedHeader a m = .Err err) :
    d.next_frame m = ok (.Err err, d) := by
  obtain ⟨i, add, _, get, _⟩ := fullHeader b
  simp [FrameDecoder.next_frame, add, get, headerCopy,
    core.result.Result.unwrap, parseHeader, bad, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem nextBody {d} (a : Std.Array Std.U8 10#usize) (xs : List Std.U8)
    (b : Buffered d (a.val ++ xs)) (m : Std.U64) {h} (good : expectedHeader a m = .Ok h)
    (fits : UScalar.inBounds .Usize (d.pos.val + 10 + h.length.val)) :
    if xs.length < h.length.val then Waiting d m (a.val ++ xs)
    else Delivered d m h (xs.take h.length.val) (xs.drop h.length.val) := by
  obtain ⟨i, add, pos, get, size, rest⟩ := fullHeader b
  have cast := UScalar.cast_inBounds_spec .Usize h.length (by scalar_tac)
  simp only [lift, WP.spec_ok] at cast
  obtain ⟨j, advance, stop⟩ := specResult (UScalar.add_spec (x := i)
    (y := UScalar.cast .Usize h.length) (by scalar_tac))
  rw [cast] at stop
  simp [Waiting, Delivered, FrameDecoder.next_frame, add, get, headerCopy,
    core.result.Result.unwrap, parseHeader, good, core.result.Result.Insts.CoreOpsTry.branch,
    lift, advance]
  split
  · obtain ⟨e, compact, zero, all⟩ := compacted b
    refine ⟨e, ?_, zero, all⟩
    have short : d.buf.val.length < j.val := by omega
    simp [short, compact]
  · have room : j.val ≤ d.buf.val.length := by omega
    obtain ⟨s, index, slice, _⟩ := specResult (alloc.vec.Vec.index_Range_spec d.buf ⟨i, j⟩
      (by scalar_tac) room)
    obtain ⟨v, clone, same⟩ := specResult (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s
      (by intros; rfl))
    refine ⟨v, { d with pos := j }, ?_, ?_, rfl, ?_, room, ?_⟩
    · simp [not_lt.mpr room, index, clone]
    · change v.slice.val = _
      simp [← same, slice, List.slice, rest, stop]
    · simp; omega
    · simp [unread, stop, ← List.drop_drop, rest]

theorem splitFrame {d : FrameDecoder} (m : Std.U64)
    (a : Std.Array Std.U8 10#usize) (h : Header) (good : expectedHeader a m = .Ok h)
    (body tail : List Std.U8) (len : body.length = h.length.val)
    (cut : Nat) (shorter : cut < 10 + body.length)
    (b : Buffered d ((a.val ++ body).take cut))
    (room : UScalar.inBounds .Usize (d.pos.val + 10 + body.length))
    (bytes : Slice Std.U8) (rest : bytes.val = (a.val ++ body).drop cut ++ tail)
    (fits : UScalar.inBounds .Usize (10 + body.length + tail.length)) :
    ∃ e f, d.next_frame m = ok (.Ok none, e) ∧ e.push bytes = ok f ∧ Delivered f m h body tail := by
  have n : a.val.length = 10 := by simp
  have wait : Waiting d m ((a.val ++ body).take cut) := by
    by_cases short : cut < 10
    · exact needHeader b m (by unfold UScalar.inBounds at room ⊢; omega)
        (by rw [List.length_take]; omega)
    · rw [List.take_append, List.take_of_length_le (by omega : a.val.length ≤ cut)] at b ⊢
      have step := nextBody a _ b m good (by rw [← len]; exact room)
      rw [ite_eq_left (by rw [List.length_take]; omega)] at step
      exact step
  obtain ⟨e, first, zero, buf⟩ := wait
  have buffered : Buffered e ((a.val ++ body).take cut) := by simp [Buffered, unread, zero, buf]
  have joined : (a.val ++ body).take cut ++ bytes.val = a.val ++ body ++ tail := by
    rw [rest, ← List.append_assoc, List.take_append_drop]
  obtain ⟨f, push, pos, _, ready⟩ := pushBytes buffered bytes (by
    rw [buf, ← List.length_append, joined, List.length_append, List.length_append, n]
    exact fits)
  rw [joined, List.append_assoc] at ready
  have step := nextBody a _ ready m good (by rw [pos, zero, ← len]; unfold UScalar.inBounds at fits ⊢; omega)
  rw [ite_eq_right (by rw [List.length_append]; omega), ← len, List.take_left, List.drop_left] at step
  exact ⟨e, f, first, push, step⟩

theorem decoderExample :
    let a := Std.Array.from (n := 10#usize)
      [0x13#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp)
    let b := Std.Array.from (n := 10#usize)
      [0x11#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 2#u8, 0#u8, 0#u8, 0#u8] (by simp)
    let start := Slice.from (a.val ++ b.val ++ [65#u8]) (by scalar_tac)
    let more := Slice.from [66#u8, 0x13#u8] (by scalar_tac)
    let d : FrameDecoder := ⟨⟨start⟩, 0#usize⟩
    ∃ e f g v,
      d.next_frame (2#u64) = ok (.Ok (some (⟨.Close, 1#u32, 0#u32⟩, v)), e) ∧ v.val = [] ∧
      e.next_frame (2#u64) = ok (.Ok none, f) ∧ f.push more = ok g ∧
      Delivered g (2#u64) ⟨.Input, 0x04030201#u32, 2#u32⟩ [65#u8, 66#u8] [0x13#u8] := by
  intro a b start more d
  have ready : Buffered d (a.val ++ (b.val ++ [65#u8])) := by
    simp [Buffered, unread, d, start, alloc.vec.Vec.val]
  have one := nextBody a _ ready (2#u64) (h := ⟨.Close, 1#u32, 0#u32⟩) rfl
    (by simp [d, UScalar.inBounds]; scalar_tac)
  simp at one
  obtain ⟨v, e, first, empty, _, pos, left⟩ := one
  have buf : Buffered e ((b.val ++ [65#u8, 66#u8]).take 11) := by
    rw [List.take_append, List.take_of_length_le (by simp : b.val.length ≤ 11)]
    simpa using left
  obtain ⟨f, g, none, push, second⟩ := splitFrame (d := e) (2#u64) b
    ⟨.Input, 0x04030201#u32, 2#u32⟩ rfl [65#u8, 66#u8] [0x13#u8] rfl 11 (by simp)
    buf (by rw [pos]; simp [d]; scalar_tac) more rfl (by scalar_tac)
  exact ⟨e, f, g, v, first, empty, none, push, second⟩

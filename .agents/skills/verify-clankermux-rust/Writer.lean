import Forwarding
import Packet.Funs

open Aeneas Aeneas.Std Result ControlFlow Packed.frame
namespace Writer

abbrev Bytes := alloc.vec.Vec Std.U8
abbrev Cursor := core.slice.iter.Iter Bytes
def pending (it : Cursor) := it.slice.val.drop it.i
def payload (xs : List Bytes) := xs.flatMap alloc.vec.Vec.val

private theorem advance (it : Cursor) :
    ∃ rest, core.slice.iter.IteratorSliceIter.next it = ok ((pending it).head?, rest) ∧
      pending rest = (pending it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next pending
  split
  next h =>
    refine ⟨⟨it.slice, it.i + 1⟩, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem (show it.i < it.slice.val.length from h)]
      rfl
    · simp [List.tail_drop]
  next h =>
    refine ⟨it, ?_, ?_⟩ <;> simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

private theorem extend (out : Bytes) (xs : Slice Std.U8)
    (fits : out.val.length + xs.val.length ≤ Std.Usize.max) :
    ∃ v, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out xs = ok v ∧
      v.val = out.val ++ xs.val := by
  unfold alloc.vec.Vec.val at fits
  simp [alloc.vec.Vec.extend_from_slice, cloneBytes, fits, alloc.vec.Vec.val, alloc.vec.Vec.from]

theorem appendParts (xs : List Bytes) (it : Cursor) (out : Bytes) (rest : pending it = xs)
    (fits : out.val.length + (payload xs).length ≤ Std.Usize.max) :
    ∃ v, owned_parts_loop it out = ok v ∧ v.val = out.val ++ payload xs := by
  induction xs generalizing it out with
  | nil =>
    obtain ⟨t, step, _⟩ := advance it
    rw [rest] at step
    rw [owned_parts_loop, loop.eq_def]
    simp [owned_parts_loop.body, step, payload]
  | cons x xs ih =>
    obtain ⟨t, step, tail⟩ := advance it
    rw [rest] at step tail
    simp [payload] at fits
    obtain ⟨y, add, shape⟩ := extend out (alloc.vec.Vec.deref x) (by simp [alloc.vec.Vec.deref]; omega)
    simp [alloc.vec.Vec.deref] at shape
    obtain ⟨z, next, val⟩ := ih t y tail (by simp [shape, payload]; omega)
    rw [owned_parts_loop, loop.eq_def]
    unfold owned_parts_loop at next
    refine ⟨z, ?_, by simp [val, shape, payload]⟩
    have push : owned_parts_loop.body it out = ok (cont (t, y)) := by
      simp [owned_parts_loop.body,step,add]
    simp only [push, bind_ok]
    exact next

abbrev Counts := core.iter.adapters.map.Map Cursor owned_parts.closure

def lengths : core.iter.traits.iterator.Iterator Counts Std.Usize :=
  Packed.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Bytes)
    owned_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared0VecU8Usize

def count (it : Cursor) (acc : Std.Usize) := Usize.sumFrom lengths ⟨it, ()⟩ acc

private theorem nextLength (it : Cursor) :
    ∃ t, lengths.next ⟨it, ()⟩ = ok ((pending it).head?.map alloc.vec.Vec.len, ⟨t, ()⟩) ∧
      pending t = (pending it).tail := by
  obtain ⟨t, step, rest⟩ := advance it
  refine ⟨t, ?_, rest⟩
  cases e : (pending it).head? <;>
    simp [lengths, Packed.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      Packed.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.IteratorSliceIter, step, e,
      owned_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared0VecU8Usize,
      owned_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared0VecU8Usize.call_mut]

theorem sumParts (xs : List Bytes) (it : Cursor) (a : Std.Usize) (rest : pending it = xs)
    (fits : a.val + (payload xs).length ≤ Std.Usize.max) :
    ∃ n, count it a = ok n ∧ n.val = a.val + (payload xs).length := by
  induction xs generalizing it a with
  | nil =>
    obtain ⟨t, step, _⟩ := nextLength it
    rw [rest] at step
    rw [count, Usize.sumFrom, loop.eq_def]
    simp [step, payload]
  | cons x xs ih =>
    obtain ⟨t, step, tail⟩ := nextLength it
    rw [rest] at step tail
    simp [payload] at fits
    obtain ⟨b, add, shape⟩ := specResult (UScalar.add_spec (x := a) (y := alloc.vec.Vec.len x)
      (by scalar_tac))
    simp at shape
    obtain ⟨n, next, val⟩ := ih t b tail (by simp [payload, shape]; omega)
    refine ⟨n, ?_, by simp [val, shape, payload, Nat.add_assoc]⟩
    rw [count, Usize.sumFrom, loop.eq_def]
    simp [step, add]
    exact next

private theorem decideParts (k : proto.frame.FrameType) (ch : Std.U32) (parts : Slice Bytes)
    (fits : 10 + (payload parts.val).length ≤ Std.Usize.max)
    : if (payload parts.val).length ≤ Std.U32.max then
        ∃ out, owned_parts k ch parts = ok out ∧
          out.val.map U8.bv = V2.encodeHeader ⟨kind k, ch.bv, BitVec.ofNat 32 (payload parts.val).length⟩ ++
            (payload parts.val).map U8.bv
      else owned_parts k ch parts = fail .panic := by
  obtain ⟨n, sum, value⟩ := sumParts parts.val ⟨parts, 0⟩ 0#usize
    (by simp [pending]) (by simp; omega)
  simp at value
  have sum' : Usize.Insts.CoreIterTraitsAccumSumUsize.sum lengths ⟨⟨parts, 0⟩, ()⟩ = ok n := sum
  obtain ⟨capacity, add, _⟩ := specResult (UScalar.add_spec (x := 10#usize) (y := n) (by scalar_tac))
  unfold lengths at sum'
  obtain ⟨r, cast, yes, err⟩ := specResult (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  simp only [owned_parts, core.slice.Slice.iter, Packed.core.iter.traits.iterator.Iterator.map.default,
    Packed.core.iter.traits.iterator.Iterator.sum.default, bind_ok, sum', HEADER_LEN, add, cast]
  split
  · obtain ⟨size, rfl, len⟩ := yes (by omega)
    obtain ⟨header, coded, view⟩ := encodeHeaderV2 k ch size
    simp only [bind_ok, core.result.Result.expect, encode_header, coded, lift,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    obtain ⟨start, first, shape⟩ := extend (alloc.vec.Vec.with_capacity Std.U8 capacity) header.to_slice
      (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
    simp [alloc.vec.Vec.with_capacity] at shape
    obtain ⟨w, loop, bytes⟩ := appendParts parts.val ⟨parts, 0⟩ start (by simp [pending])
      (by simp [shape, fits])
    refine ⟨w, by rw [first, bind_ok]; exact loop, ?_⟩
    simp [bytes, shape, view, headerView, ← value, ← len]
  · rw [err (by omega)]
    simp [core.result.Result.expect]

theorem emit (k : proto.frame.FrameType) (ch : Std.U32) (parts : Slice Bytes)
    (fits : 10 + (payload parts.val).length ≤ Std.Usize.max)
    (bound : (payload parts.val).length ≤ Std.U32.max) :
    ∃ out, owned_parts k ch parts = ok out ∧
      out.val.map U8.bv = V2.encodeHeader ⟨kind k, ch.bv, BitVec.ofNat 32 (payload parts.val).length⟩ ++
        (payload parts.val).map U8.bv := by
  simpa [bound] using decideParts k ch parts fits

theorem tooLong (k : proto.frame.FrameType) (ch : Std.U32) (parts : Slice Bytes)
    (fits : 10 + (payload parts.val).length ≤ Std.Usize.max)
    (large : Std.U32.max < (payload parts.val).length) :
    owned_parts k ch parts = fail .panic := by
  simpa [Nat.not_le_of_gt large] using decideParts k ch parts fits

def own (s : Slice Std.U8) := alloc.vec.Vec.from s.val (by scalar_tac)

def twin : proto.EncodeParts := fun k ch slices =>
  owned_parts k ch (Slice.from (slices.val.map own) (by simp))

def packet (k : V2.FrameKind) (ch : BitVec 32) (xs : V2.WireBytes) :=
  V2.encodeHeader ⟨k, ch, BitVec.ofNat 32 xs.length⟩ ++ xs

theorem emitProjected (k : proto.frame.FrameType) (ch : Std.U32) (parts : Slice (Slice Std.U8))
    (tag : V2.FrameKind) (channel : BitVec 32) (chunks : List V2.WireBytes)
    (view : proto.projected k ch parts = (tag, channel, chunks))
    (fits : 10 + chunks.flatten.length ≤ Std.Usize.max)
    (bound : chunks.flatten.length ≤ Std.U32.max) :
    ∃ out, twin k ch parts = ok out ∧ out.val.map U8.bv = packet tag channel chunks.flatten := by
  cases view
  let v : Slice Bytes := Slice.from (parts.val.map own) (by simp)
  have h : (payload v.val).map U8.bv = (parts.val.map fun s => s.val.map U8.bv).flatten := by
    simp [payload, v, List.flatMap_def, Function.comp_def, own, alloc.vec.Vec.from, alloc.vec.Vec.val]
  rw [← h, List.length_map] at fits bound
  obtain ⟨out, tx, bytes⟩ := emit k ch v fits bound
  refine ⟨out, tx, ?_⟩
  simp only [packet, ← h, List.length_map, bytes]

theorem plain (t : proto.frame.FrameType) (ch : Std.U32) (body : Slice Std.U8)
    (fits : 10 + body.val.length ≤ Std.Usize.max) (bound : body.val.length ≤ Std.U32.max) :
    ∃ out, proto.frame.encode_frame twin t ch body = ok out ∧
      out.val.map U8.bv = packet (kind t) ch.bv (body.val.map U8.bv) := by
  obtain ⟨a, b, c, wrap, view⟩ := proto.plainCall t ch body
  rw [wrap]
  simpa using emitProjected _ _ _ _ _ _ view (by simpa using fits) (by simpa using bound)

theorem output (ch : Std.U32) (offset : Std.U64) (first second : Slice Std.U8)
    (fits : 10 + (8 + (first.val.length + second.val.length)) ≤ Std.Usize.max)
    (bound : 8 + (first.val.length + second.val.length) ≤ Std.U32.max) :
    ∃ out, proto.frame.encode_output_frame twin ch offset first second = ok out ∧
      out.val.map U8.bv = packet .output ch.bv
        (V2.offsetBytes offset.bv ++ (first.val ++ second.val).map U8.bv) := by
  obtain ⟨a, b, c, wrap, view⟩ := proto.outputCall ch offset first second
  rw [wrap]
  simpa using emitProjected _ _ _ _ _ _ view
    (by simpa [V2.offsetLength, V2.outputOffsetLen] using fits)
    (by simpa [V2.offsetLength, V2.outputOffsetLen] using bound)

structure Packet (bytes : Bytes) (h : V2.Header) (body : V2.WireBytes) (limit : Nat) : Prop where
  wire : bytes.val.map U8.bv = V2.encodeHeader h ++ body
  size : h.length.toNat = body.length
  fits : body.length ≤ limit

theorem roundTrip (ch : Std.U32) (offset : Std.U64) (first second : Slice Std.U8)
    (fits : 10 + (8 + (first.val.length + second.val.length)) ≤ Std.Usize.max)
    (bound : 8 + (first.val.length + second.val.length) ≤ Std.U32.max)
    (maxFrame : Nat) (room : 8 + (first.val.length + second.val.length) ≤ maxFrame) :
    ∃ bytes h body, proto.frame.encode_output_frame twin ch offset first second = ok bytes ∧
      V2.parseFrame (bytes.val.map U8.bv) maxFrame = .ok (h, body) ∧
      h.kind = .output ∧ h.channel = ch.bv ∧
      V2.parseOutput body = some (offset.bv, (first.val ++ second.val).map U8.bv) ∧
      Packet bytes h body maxFrame ∧ body = V2.offsetBytes offset.bv ++ (first.val ++ second.val).map U8.bv := by
  obtain ⟨v, success, bytes⟩ := output ch offset first second fits bound
  let body := V2.offsetBytes offset.bv ++ (first.val ++ second.val).map U8.bv
  have len : body.length = 8 + (first.val.length + second.val.length) := by
    simp [body, V2.offsetLength, V2.outputOffsetLen]
  have size : (BitVec.ofNat 32 body.length).toNat = body.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    scalar_tac
  refine ⟨v, ⟨.output, ch.bv, BitVec.ofNat 32 body.length⟩, body, success, ?_, rfl, rfl,
    V2.offsetRoundTrip _ _, ⟨bytes, size, len.le.trans room⟩, rfl⟩
  rw [bytes]
  exact V2.frameRoundTrip _ body _ (size.le.trans (len.le.trans room)) size

end Writer

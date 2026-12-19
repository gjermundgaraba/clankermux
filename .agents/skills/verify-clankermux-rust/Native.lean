import Batch
open Aeneas Aeneas.Std Result entry entry.accept entry.stream
namespace Native

section
attribute [local simp] core.fmt.rt.Argument core.fmt.Arguments
  core.fmt.rt.Argument.new_display core.fmt.Arguments.new
  alloc.fmt.format entry.core.hint.must_use core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

theorem checkMarker (a : Attachment) (seq offset : Std.U64)
    (room : a.cursor.marker.val < Std.U64.max) :
    a.check_marker seq offset =
      if offset = a.cursor.offset ∧ seq.val = a.cursor.marker.val + 1 then
        ok (.Ok (), ⟨{a.cursor with marker := seq}⟩)
      else ok (.Err (.Desync ""), a) := by
  obtain ⟨i, add, val⟩ := checkedSum a.cursor.marker (1#u64)
    (n := a.cursor.marker.val + 1) (by scalar_tac) rfl
  have pos : offset = a.cursor.offset ↔ offset.val = a.cursor.offset.val :=
    ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
  simp [Attachment.check_marker, add, val, pos, ite_and]

variable (a : Attachment) (channel length : Std.U32) (payload : alloc.vec.Vec Std.U8)
    (offset : Std.U64) (bytes : Slice Std.U8) (r : proto.message.Resized) (e : proto.message.Exited)

theorem output (final : Std.U64) (pos : offset = a.cursor.offset)
    (total : final.val = a.cursor.offset.val + bytes.val.length) :
    a.parsed ⟨⟨.Output, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Ok (), ⟨{a.cursor with offset := final}⟩) := by
  obtain ⟨i, add, val⟩ := checkedSum a.cursor.offset (UScalar.cast .U64 bytes.len)
    final.hBounds (by simp [total])
  rw [UScalar.eq_of_val_eq val] at add
  simp [Attachment.parsed, pos, lift, add]

theorem outputDesync (bad : offset ≠ a.cursor.offset) :
    a.parsed ⟨⟨.Output, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Err (.Desync ""), a) := by
  simp [Attachment.parsed, bad]

theorem resized (pos : r.offset = a.cursor.offset)
    (next : r.seq.val = a.cursor.marker.val + 1) :
    a.parsed ⟨⟨.Resized, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Ok (), ⟨{a.cursor with marker := r.seq}⟩) := by
  have room : a.cursor.marker.val < Std.U64.max := by scalar_tac
  simp [Attachment.parsed, checkMarker a r.seq r.offset room, ite_eq_left (And.intro pos next)]

theorem resizedDesync (room : a.cursor.marker.val < Std.U64.max)
    (bad : ¬(r.offset = a.cursor.offset ∧ r.seq.val = a.cursor.marker.val + 1)) :
    a.parsed ⟨⟨.Resized, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Err (.Desync ""), a) := by
  simp [Attachment.parsed, checkMarker a r.seq r.offset room, ite_eq_right bad]

theorem exited (pos : e.offset = a.cursor.offset)
    (next : e.seq.val = a.cursor.marker.val + 1) :
    a.parsed ⟨⟨.Exited, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Ok (), ⟨{a.cursor with marker := e.seq}⟩) := by
  have room : a.cursor.marker.val < Std.U64.max := by scalar_tac
  simp [Attachment.parsed, checkMarker a e.seq e.offset room, ite_eq_left (And.intro pos next)]

theorem exitedDesync (room : a.cursor.marker.val < Std.U64.max)
    (bad : ¬(e.offset = a.cursor.offset ∧ e.seq.val = a.cursor.marker.val + 1)) :
    a.parsed ⟨⟨.Exited, channel, length⟩, payload⟩ offset bytes r e =
      ok (.Err (.Desync ""), a) := by
  simp [Attachment.parsed, checkMarker a e.seq e.offset room, ite_eq_right bad]
end

def Numbered (a : Nat) : List Recorded → Prop
  | [] => True
  | m :: tail => m.seq = a + 1 ∧ Numbered (a + 1) tail

theorem consecutive {ms : List Marker} {a : Nat} (chain : Chain (a + ms.length) ms)
    (order : OrderedOffsets ms) (endPos : Nat) :
    Numbered a ((ms.map record).filter (fun m => decide (m.offset ≤ endPos))) := by
  induction ms generalizing a with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨later, sorted⟩ := List.pairwise_cons.mp order
    by_cases due : m.offset.val ≤ endPos
    · rw [List.length_cons, Nat.add_comm ms.length, ← Nat.add_assoc, Chain] at chain
      have seq : m.seq.val = a + 1 := Nat.add_right_cancel chain.1.2
      simp [record, due, Numbered, seq, ih chain.2 sorted]
    · have empty : (ms.map record).filter (fun n => decide (n.offset ≤ endPos)) = [] := by
        simp only [List.filter_eq_nil_iff, List.forall_mem_map, decide_eq_true_eq]
        exact fun n hn le => due ((later n hn).trans le)
      simp [record, due, empty, Numbered]

private def frame (tag : entry.proto.frame.FrameType) (ch : Std.U32) : Frame :=
  ⟨⟨tag, ch, 0#u32⟩, alloc.vec.Vec.new _⟩

private def unusedResize : proto.message.Resized := ⟨0#u64, 0#u64, 0#u16, 0#u16⟩
private def unusedExit : proto.message.Exited := ⟨0#u64, 0#u64, .Code 0#i32⟩
private def empty : Slice Std.U8 := Slice.from [] (by scalar_tac)

def Accepts (a : Attachment) (t : Trace) (b : Attachment) : Prop :=
  match t with
  | .Output ch off left right =>
    ∃ data : Slice Std.U8, data.val = left.val ++ right.val ∧
      a.parsed (frame .Output ch) off data unusedResize unusedExit = ok (.Ok (), b)
  | .Json .Resized ch (.Resized r) =>
    a.parsed (frame .Resized ch) 0#u64 empty r unusedExit = ok (.Ok (), b)
  | .Json .Exited ch (.Exited e) =>
    a.parsed (frame .Exited ch) 0#u64 empty unusedResize e = ok (.Ok (), b)
  | _ => False

inductive Accepted : Attachment → List Trace → Attachment → Prop where
  | done {a} : Accepted a [] a
  | step {a b c t ts} : Accepts a t b → Accepted b ts c → Accepted a (t :: ts) c

def atCursor (inc : String) (offset marker : Std.U64) : Attachment :=
  ⟨⟨inc, offset, marker⟩⟩

theorem consume {ch b xs ms fs} {limit : Std.Usize} (frames : Consumes ch limit.val b xs ms fs)
    (inc : String) (start seq finish last : Std.U64) (pos : start.val = b)
    (numbered : Numbered seq.val ms) (endPos : finish.val = b + xs.length)
    (endSeq : last.val = seq.val + ms.length) :
    Accepted (atCursor inc start seq) fs (atCursor inc finish last) := by
  induction frames generalizing start seq with
  | done =>
    simp at endPos endSeq
    rw [UScalar.eq_of_val_eq (endPos.trans pos.symm), UScalar.eq_of_val_eq endSeq]
    exact .done
  | marker m tied _ ih =>
    rw [Numbered] at numbered
    have offset := UScalar.eq_of_val_eq (tied.trans pos.symm)
    have next : m.seq.val = seq.val + 1 := numbered.1
    refine .step ?_ (ih start m.seq pos (by rw [next]; exact numbered.2) endPos (by simp at endSeq; omega))
    cases m with
    | mk n o kind =>
      cases kind with
      | Resized cols rows =>
        exact resized (atCursor inc start seq) ch 0#u32 (alloc.vec.Vec.new _) 0#u64 empty
          ⟨n, o, cols, rows⟩ unusedExit offset next
      | Exited status =>
        exact exited (atCursor inc start seq) ch 0#u32 (alloc.vec.Vec.new _) 0#u64 empty
          unusedResize ⟨n, o, status⟩ offset next
  | @output off xs ms fs left right _ bounded _ ih =>
    have small : (left.val ++ right.val).length ≤ Std.Usize.max := by scalar_tac
    let data := Slice.from (left.val ++ right.val) small
    simp only [List.length_append] at endPos
    have room : UScalar.inBounds .U64 (off.val + (left.val ++ right.val).length) := by
      simp only [List.length_append]; scalar_tac
    let mid := UScalar.ofNatCore _ room
    refine .step ?_ (ih mid seq (UScalar.ofNatCore_val_eq room) numbered
      (by simp only [List.length_append]; omega) endSeq)
    refine ⟨data, by simp [data], ?_⟩
    exact output (atCursor inc start seq) ch 0#u32 (alloc.vec.Vec.new _) off data unusedResize
      unusedExit mid (UScalar.eq_of_val_eq pos.symm) (by simp [atCursor, mid, data, pos])

theorem acceptsBatch {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : Task)
    (budget : Std.Usize) (frames : alloc.vec.Vec Trace)
    (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frameSize : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + budget.val))
    (space : frames.val.length + (ms.length - t.cursor.marker.val) +
      min (xs.length - t.cursor.offset.val) budget.val < Std.Usize.max)
    (inc : String) {pending y n}
    (input : frameInput (withSplit s cut) t.cursor.marker = ok pending)
    (run : BatchRun (withSplit s cut) ⟨t, frames, pending, budget⟩ y n) :
    ∃ suffix, y.frames.val = frames.val ++ suffix ∧
      Accepted (atCursor inc t.cursor.offset t.cursor.marker) suffix
        (atCursor inc y.task.cursor.offset y.task.cursor.marker) := by
  obtain ⟨p, z, _, suffix, init, _, chain, _, pos, seq, _, _, _, _, _, _, out, used⟩ :=
    replayBatch r fits cut t budget frames ready frameSize room space
  have same := ok_injective (init.symm.trans input)
  subst p
  obtain ⟨rfl, _⟩ := batchUnique run chain
  obtain ⟨q, _, _, eq, sorted, nums⟩ := pendingMarkers r cut _ _ ready
  refine ⟨suffix, out, consume used inc _ _ _ _ rfl ?_ ?_ seq⟩
  · unfold through
    rw [← eq]
    exact consecutive nums sorted _
  · rw [pos, List.length_take, List.length_drop, min_eq_left (min_le_left ..)]

namespace Example
open FrameExample

def Linked (s : entry.stream.Stream) (a : Std.U64) (budget : Std.Usize) (b m : Nat) :=
  let t : Task := ⟨⟨5#u64, a⟩, 10#usize, 7#u32⟩
  ∃ pending y n, frameInput (withSplit s 3) a = ok pending ∧
    BatchRun (withSplit s 3) ⟨t, alloc.vec.Vec.new _, pending, budget⟩ y n ∧
    y.task.cursor.offset.val = b ∧ y.task.cursor.marker.val = m ∧
    Accepted (atCursor "live" 5#u64 a) y.frames.val
      (atCursor "live" y.task.cursor.offset y.task.cursor.marker)

theorem replay :
    ∃ s, Reachable 8#usize 4#usize bytes markers s ∧
       Linked s 0#u64 8#usize 13 4 ∧ Linked s 1#u64 0#usize 5 2 := by
  obtain ⟨s, r⟩ := history
  have run (a : Std.U64) (budget : Std.Usize)
      (ready : Ready 8#usize 4#usize bytes markers 5 a.val) (bound : budget.val ≤ 8) :
      Linked s a budget (5 + budget.val) (a.val + (through markers a.val (5 + budget.val)).length) := by
    let t : Task := ⟨⟨5#u64, a⟩, 10#usize, 7#u32⟩
    let fs := alloc.vec.Vec.new Trace
    have fits : UScalar.inBounds .U64 bytes.length := by simp [bytes, UScalar.inBounds]
    have room : UScalar.inBounds .U64 (t.cursor.offset.val + budget.val) := by
      simp [t, UScalar.inBounds]; omega
    have space : fs.val.length + (markers.length - t.cursor.marker.val) +
        min (bytes.length - t.cursor.offset.val) budget.val < Std.Usize.max := by
      simp [fs, t, markers, resizes, bytes]; scalar_tac
    obtain ⟨pending, y, n, _, input, _, steps, _, pos, seq, _⟩ :=
      replayBatch r fits 3 t budget fs ready (by simp [t]) room space
    obtain ⟨suffix, eq, accepted⟩ :=
      acceptsBatch r fits 3 t budget fs ready (by simp [t]) room space "live" input steps
    simp [bytes, min_eq_right bound, t] at pos seq
    refine ⟨pending, y, n, input, steps, pos, seq, ?_⟩
    simpa [eq, fs] using accepted
  refine ⟨s, r, run 0#u64 8#usize ?_ (by simp), run 1#u64 0#usize ?_ (by simp)⟩
  all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [bytes, markers, resizes, record, third, last, expired, earlier]

def atMax : Attachment := ⟨⟨"inc", 5#u64, 18446744073709551615#u64⟩⟩
theorem overflow :
    atMax.check_marker (0#u64) (6#u64) = fail .integerOverflow ∧
    atMax.check_marker (0#u64) (5#u64) = fail .integerOverflow := by
  simp [atMax, Attachment.check_marker, checkedAdd, UScalar.tryMk, UScalar.tryMkOpt,
    Result.ofOption]
end Example

end Native

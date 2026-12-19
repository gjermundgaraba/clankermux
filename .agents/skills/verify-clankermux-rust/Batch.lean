import Frames
open Aeneas Aeneas.Std Result entry.stream
set_option maxHeartbeats 2000000

structure BatchState where
  task : entry.Task
  frames : alloc.vec.Vec entry.Trace
  pending : List Marker
  budget : Std.Usize

def Turn (s : entry.stream.Stream) (x : BatchState) (more : Bool) (y : BatchState) :=
  entry.Task.pull markerIter x.task s x.frames x.pending x.budget =
    ok ((more, y.frames, y.budget, y.pending), y.task)

inductive BatchRun (s : entry.stream.Stream) : BatchState → BatchState → Nat → Prop where
  | stop {x y} : Turn s x false y → BatchRun s x y 1
  | more {x y z n} : Turn s x true y → BatchRun s y z n → BatchRun s x z (n+1)

inductive Consumes (ch : Std.U32) (limit : Nat) :
    Nat → List Std.U8 → List Recorded → List entry.Trace → Prop where
  | done {b} : Consumes ch limit b [] [] []
  | marker {b xs ms fs} (m : Marker) : m.offset.val = b → Consumes ch limit b xs ms fs →
      Consumes ch limit b xs (record m :: ms) (descriptor ch m :: fs)
  | output {b : Std.U64} {xs ms fs} (left right : alloc.vec.Vec Std.U8) :
      0 < (left.val ++ right.val).length → (left.val ++ right.val).length + 8 ≤ limit →
      Consumes ch limit (b.val + (left.val ++ right.val).length) xs ms fs →
      Consumes ch limit b.val ((left.val ++ right.val) ++ xs) ms (.Output ch b left right :: fs)

def through (ms : List Recorded) (a e : Nat) :=
  (ms.drop a).filter (fun m => decide (m.offset ≤ e))

private theorem sameTurn {s x a b y z} (h : Turn s x a y) (g : Turn s x b z) :
    a = b ∧ y = z := by
  cases y
  cases z
  have same := ok_injective (h.symm.trans g)
  simp only [Prod.mk.injEq] at same
  simp only [BatchState.mk.injEq]
  exact ⟨same.1.1, same.2, same.1.2.1, same.1.2.2.2, same.1.2.2.1⟩

theorem batchUnique {s x y z n m} (r : BatchRun s x y n) (q : BatchRun s x z m) :
    y = z ∧ n = m := by
  induction r generalizing z m with
  | stop h =>
    cases q with
    | stop g => exact ⟨(sameTurn h g).2, rfl⟩
    | more g _ => cases (sameTurn h g).1
  | more h _ ih =>
    cases q with
    | stop g => cases (sameTurn h g).1
    | more g tail =>
      obtain ⟨_, rfl⟩ := sameTurn h g
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

private theorem consumeDue {ch : Std.U32} {limit b : Nat} {xs : List Std.U8} {ms : List Recorded}
    {fs : List entry.Trace} {due : List Marker} (ties : ∀ m ∈ due, m.offset.val = b)
    (tail : Consumes ch limit b xs ms fs) :
    Consumes ch limit b xs (due.map record ++ ms) (due.map (descriptor ch) ++ fs) := by
  induction due with
  | nil => exact tail
  | cons m due ih =>
    obtain ⟨atByte, rest⟩ := List.forall_mem_cons.mp ties
    exact .marker m atByte (ih rest)

private theorem consumeOutput {ch : Std.U32} {limit firstLen : Nat} {b : Std.U64} {bytes xs : List Std.U8}
    {ms : List Recorded} {extra fs : List entry.Trace} (out : OutputFrames ch b bytes firstLen extra)
    (pos : 0 < bytes.length) (fits : bytes.length + 8 ≤ limit)
    (tail : Consumes ch limit (b.val + bytes.length) xs ms fs) :
    Consumes ch limit b.val (bytes ++ xs) ms (extra ++ fs) := by
  obtain ⟨left, right, rfl, rfl, _⟩ := out
  exact .output left right pos fits tail

private theorem throughDrain {ms : List Recorded} {a b e : Nat} {due later : List Marker}
    (h : (due ++ later).map record = ms.drop a) (ties : ∀ m ∈ due, m.offset.val = b) (le : b ≤ e) :
    through ms a e = due.map record ++ through ms (a + due.length) e := by
  unfold through
  rw [← List.drop_drop, ← h, List.map_append, List.drop_left' (List.length_map record), List.filter_append]
  congr 1
  simp only [List.filter_eq_self, List.forall_mem_map, decide_eq_true_eq]
  exact fun m hm => (ties m hm).le.trans le

private theorem throughStop {ms : List Recorded} {a b : Nat} {due later : List Marker}
    (h : (due ++ later).map record = ms.drop a) (ties : ∀ m ∈ due, m.offset.val = b)
    (future : ∀ m ∈ later, b < m.offset.val) : through ms a b = due.map record := by
  rw [throughDrain h ties (Nat.le_refl b)]
  unfold through
  rw [← List.drop_drop, ← h, List.map_append, List.drop_left' (List.length_map record)]
  simp only [List.append_right_eq_self, List.filter_eq_nil_iff, List.forall_mem_map, decide_eq_true_eq]
  exact fun m hm => Nat.not_le_of_lt (future m hm)

theorem replayBatch {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : entry.Task)
    (budget : Std.Usize) (frames : alloc.vec.Vec entry.Trace)
    (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + budget.val))
    (space : frames.val.length + (ms.length - t.cursor.marker.val) +
      min (xs.length - t.cursor.offset.val) budget.val < Std.Usize.max) :
    let b := t.cursor.offset.val
    let a := t.cursor.marker.val
    let d := min (xs.length - b) budget.val
    let stream := withSplit s cut
    ∃ pending y n suffix,
      frameInput stream t.cursor.marker = ok pending ∧ pending.map record = ms.drop a ∧
      BatchRun stream ⟨t, frames, pending, budget⟩ y n ∧ n ≤ d + 1 ∧
      y.task.cursor.offset.val = b + d ∧
      y.task.cursor.marker.val = a + (through ms a (b + d)).length ∧
      y.budget.val = budget.val - d ∧ y.task.channel = t.channel ∧ y.task.max_frame = t.max_frame ∧
      Ready c l xs ms y.task.cursor.offset.val y.task.cursor.marker.val ∧
      stream.markers_after y.task.cursor.marker = ok y.pending ∧
      y.pending.map record = ms.drop y.task.cursor.marker.val ∧
      y.frames.val = frames.val ++ suffix ∧
      Consumes t.channel t.max_frame.val b ((xs.drop b).take d) (through ms a (b + d)) suffix := by
  dsimp only
  generalize hd : min (xs.length - t.cursor.offset.val) budget.val = d at space ⊢
  induction d using Nat.strong_induction_on generalizing t frames budget with
  | ind d ih =>
    obtain ⟨due, later, more, fs, left, pos, seq, extra, input, history, ties, future, step, pushed,
        number, next, _, remaining, result⟩ :=
      frameStep r fits cut t budget frames ready frame (by
        unfold UScalar.inBounds at room ⊢
        omega) (by omega)
    have within := ready.hi
    have valid := ready.valid
    dsimp only at result
    by_cases stop : t.cursor.offset.val = xs.length ∨ budget.val = 0
    · rw [ite_eq_left stop] at result
      obtain ⟨rfl, posEq, leftEq, rfl⟩ := result
      subst pos left
      have zero : d = 0 := by omega
      rw [zero, Nat.add_zero t.cursor.offset.val, throughStop history ties future]
      let y : BatchState := ⟨{t with cursor := ⟨t.cursor.offset, seq⟩}, fs, later, budget⟩
      refine ⟨_, y, 1, due.map (descriptor t.channel), input, history, .stop step, le_rfl, rfl,
        by simpa [y] using number, rfl, rfl, rfl, next, remaining, ?_, by simpa [y] using pushed, ?_⟩
      · change later.map record = ms.drop seq.val
        rw [number, ← List.drop_drop, ← history, List.map_append, List.drop_left' (List.length_map record)]
      · simpa using consumeDue (ch := t.channel) (limit := t.max_frame.val) ties .done
    · rw [ite_eq_right stop] at result
      obtain ⟨rfl, positive, move, debit, out⟩ := result
      let n := byteCount xs.length t.cursor.offset.val t.max_frame.val budget.val later
      have size : n ≤ d ∧ n + 8 ≤ t.max_frame.val := by unfold n byteCount; omega
      change 0 < n at positive
      change pos.val = t.cursor.offset.val + n at move
      change left.val = budget.val - n at debit
      have length : fs.val.length = frames.val.length + due.length + 1 := by
        obtain ⟨_, _, h, _⟩ := out
        simp [pushed, h, Nat.add_assoc]
      have valid' := next.valid
      let t' := {t with cursor := ⟨pos, seq⟩}
      let y : BatchState := ⟨t', fs, later, left⟩
      have room' : UScalar.inBounds .U64 (pos.val + left.val) := by
        rw [show pos.val + left.val = t.cursor.offset.val + budget.val by omega]
        exact room
      obtain ⟨pending, z, k, suffix, check, _, run, calls, last, marked, spent, sameCh, sameMax, aligned,
          after, rest, written, consumed⟩ :=
        ih (d - n) (by omega) t' left fs next frame room'
          (by dsimp [t']; omega) (by dsimp [t']; omega)
      have pendingEq : pending = later := by
        have start : frameInput (withSplit s cut) seq = ok later := by
          simp [frameInput, remaining, (iteratorView _).1]
        exact ok_injective (check.symm.trans start)
      subst pending
      have endPos : pos.val + (d - n) = t.cursor.offset.val + d := by omega
      dsimp only [t'] at marked last consumed
      rw [endPos] at last marked consumed
      have records := throughDrain history ties (Nat.le_add_right t.cursor.offset.val d)
      rw [records, ← number]
      refine ⟨_, z, k + 1, due.map (descriptor t.channel) ++ (extra ++ suffix), input, history,
        .more (y := y) step run, by omega, last, ?_, by omega, sameCh, sameMax, aligned, after, rest,
        by simp [written, pushed], ?_⟩
      · rw [List.length_append, List.length_map]; omega
      · apply consumeDue ties
        have len : ((xs.drop t.cursor.offset.val).take n).length = n := by
          rw [List.length_take, List.length_drop]; omega
        have split : (xs.drop t.cursor.offset.val).take d =
            (xs.drop t.cursor.offset.val).take n ++ (xs.drop pos.val).take (d - n) := by
          rw [move, ← List.drop_drop, ← List.take_add, Nat.add_sub_of_le size.1]
        rw [split]
        exact consumeOutput out (by rw [len]; exact positive) (by rw [len]; exact size.2)
          (by rw [len, ← move]; exact consumed)

namespace FrameExample

def Batch (s : entry.stream.Stream) (a : Std.U64) (budget : Std.Usize)
    (endByte endMarker : Nat) (xs : List Std.U8) (ms : List Recorded) :=
  ∃ pending y n,
    BatchRun (withSplit s 3)
      ⟨⟨⟨5#u64, a⟩, 10#usize, 7#u32⟩, alloc.vec.Vec.new _, pending, budget⟩ y n ∧
    pending.map record = markers.drop a.val ∧ y.pending.map record = markers.drop endMarker ∧
    y.task.cursor.offset.val = endByte ∧ y.task.cursor.marker.val = endMarker ∧ y.budget.val = 0 ∧
    Consumes (7#u32) 10 5 xs ms y.frames.val

theorem batchWitness :
    ∃ s, Reachable (8#usize) (4#usize) bytes markers s ∧
      Batch s (0#u64) (8#usize) 13 4
        [102#u8, 103#u8, 104#u8, 105#u8, 106#u8, 107#u8, 108#u8, 109#u8] markers ∧
      Batch s (0#u64) (5#usize) 10 3
        [102#u8, 103#u8, 104#u8, 105#u8, 106#u8] ((resizes ++ [third]).map record) ∧
      Batch s (1#u64) (0#usize) 5 2 [] [⟨2, 5, .Resized (90#u16) (24#u16)⟩] := by
  obtain ⟨s, r⟩ := history
  have run (a : Std.U64) (budget : Std.Usize)
      (ready : Ready (8#usize) (4#usize) bytes markers 5 a.val) (bound : budget.val ≤ 8) :
      let ms := through markers a.val (5 + budget.val)
      Batch s a budget (5 + budget.val) (a.val + ms.length) ((bytes.drop 5).take budget.val) ms := by
    obtain ⟨pending, y, n, fs, _, input, steps, _, pos, seq, debit, _, _, _, _, rest, out, consume⟩ :=
      replayBatch r (by simp [bytes, UScalar.inBounds]) 3 ⟨⟨5#u64, a⟩, 10#usize, 7#u32⟩
        budget (alloc.vec.Vec.new _) ready (by simp) (by simp [UScalar.inBounds]; omega)
        (by simp [markers, resizes, bytes]; scalar_tac)
    simp [bytes, min_eq_right bound] at pos seq debit consume
    refine ⟨pending, y, n, steps, input, ?_, pos, seq, debit, ?_⟩
    · rw [← seq]
      exact rest
    · simpa [out, bytes] using consume
  refine ⟨s, r, run (0#u64) (8#usize) ?_ (by simp), run (0#u64) (5#usize) ?_ (by simp),
    run (1#u64) (0#usize) ?_ (by simp)⟩
  all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [bytes, markers, resizes, record, third, last, expired, earlier]

end FrameExample

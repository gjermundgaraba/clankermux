import Proof
open Aeneas Aeneas.Std Result entry.stream
open alloc.collections.vec_deque
set_option maxHeartbeats 2000000

abbrev markerIter := entry.alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Marker

theorem frameLimits :
    entry.PULL_BUDGET = ok (65536#usize) ∧ entry.proto.frame.OUTPUT_OFFSET_LEN.val = 8 := by
  simp [entry.PULL_BUDGET, entry.proto.frame.OUTPUT_OFFSET_LEN]
  change UScalar.tryMk .Usize ((64#usize).val * (1024#usize).val) = _
  rw [checkedMk (by scalar_tac)]
  congr 1

theorem iteratorView (xs : List Marker) :
    core.iter.traits.iterator.Iterator.peekable.default markerIter xs = ok xs ∧
      core.iter.adapters.peekable.Peekable.peek markerIter xs = ok (xs.head?, xs) := by
  simp [core.iter.traits.iterator.Iterator.peekable.default, core.iter.adapters.peekable.Peekable.peek,
    iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]

theorem iteratorTake (b : Std.U64) (xs : List Marker) :
    core.iter.adapters.peekable.Peekable.next_if markerIter
      (entry.Task.pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0MarkerBool markerIter) xs b =
      ok (match xs with
        | [] => (none, [])
        | m :: rest => if m.offset.val ≤ b.val then (some m, rest) else (none, xs)) := by
  cases xs <;> simp [core.iter.adapters.peekable.Peekable.next_if,
    iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    entry.Task.pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0MarkerBool.call_once]
  split <;> rfl

theorem exitCopies (status : entry.proto.message.Exit) :
    entry.proto.message.Exit.Insts.CoreCloneClone.clone status = ok status := by
  cases status <;> simp [entry.proto.message.Exit.Insts.CoreCloneClone.clone,
    alloc.string.String.Insts.CoreCloneClone.clone]

theorem exitRecordCopies (body : entry.proto.message.Exited) :
    entry.proto.message.Exited.Insts.CoreCloneClone.clone body = ok body := by
  simp [entry.proto.message.Exited.Insts.CoreCloneClone.clone, exitCopies]

def descriptor (ch : Std.U32) (m : Marker) : entry.Trace :=
  match m.kind with
  | .Resized cols rows => .Json .Resized ch (.Resized ⟨m.seq, m.offset, cols, rows⟩)
  | .Exited status => .Json .Exited ch (.Exited ⟨m.seq, m.offset, status⟩)

private theorem specResult {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ x, r = ok x ∧ p x := by
  cases r <;> simp_all

theorem drainMarkers (b a : Std.U64) (ch : Std.U32) (frames : alloc.vec.Vec entry.Trace)
    (due later : List Marker) (dueByCursor : ∀ m ∈ due, m.offset.val ≤ b.val)
    (future : ∀ m ∈ later, b.val < m.offset.val)
    (chain : Chain (a.val + (due ++ later).length) (due ++ later))
    (space : frames.val.length + due.length ≤ Std.Usize.max) :
    ∃ seq out, entry.Task.pull_loop markerIter ⟨b, a⟩ ch frames (due ++ later) =
        ok (b, seq, out, later) ∧ seq.val = a.val + due.length ∧
      out.val = frames.val ++ due.map (descriptor ch) := by
  unfold entry.Task.pull_loop
  induction due generalizing a frames with
  | nil =>
    refine ⟨a, frames, ?_, rfl, by simp⟩
    rw [loop.eq_1]
    cases later <;> simp [entry.Task.pull_loop.body, iteratorTake] at future ⊢
    simp [not_le.mpr future.1]
  | cons m ms ih =>
    simp only [List.cons_append, Chain, List.length_cons] at chain space
    have next : m.seq.val = a.val + 1 := by omega
    obtain ⟨more, push, appended⟩ := specResult (frames.push_spec (descriptor ch m) (by omega))
    obtain ⟨seq, out, rest, count, contents⟩ := ih m.seq more
      (fun x hx => dueByCursor x (List.mem_cons_of_mem _ hx))
      (by rw [next, Nat.add_right_comm]; exact chain.2)
      (by simp [appended]; omega)
    refine ⟨seq, out, ?_, by simp; omega, by simp [contents, appended]⟩
    have step : entry.Task.pull_loop.body markerIter ch ⟨b, a⟩ frames (m :: (ms ++ later)) =
        ok (.cont (⟨b, m.seq⟩, more, ms ++ later)) := by
      simp [entry.Task.pull_loop.body, iteratorTake, dueByCursor m (by simp)]
      refine success.mpr ⟨descriptor ch m, ?_, success.mpr ⟨more, push, rfl⟩⟩
      cases kind : m.kind <;> simp [descriptor, kind, entry.encode_json_frame,
        entry.proto.message.Resized.Insts.EntryReport.observe,
        entry.proto.message.Exited.Insts.EntryReport.observe, exitCopies, exitRecordCopies]
    rw [loop.eq_1]
    simp [step]
    exact rest

def nextByte (endPos : Nat) (later : List Marker) : Nat :=
  match later with
  | [] => endPos
  | m :: _ => m.offset.val

def byteCount (endPos b limit budget : Nat) (later : List Marker) : Nat :=
  min (min endPos (nextByte endPos later) - b) (min (limit - 8) budget)

def OutputFrames (ch : Std.U32) (b : Std.U64) (bytes : List Std.U8) (firstLen : Nat) (fs : List entry.Trace) :=
  ∃ left right, fs = [entry.Trace.Output ch b left right] ∧ left.val ++ right.val = bytes ∧
    left.val.length = min bytes.length firstLen

private theorem copyBytes (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok ⟨s⟩ := by
  obtain ⟨v, copy, same⟩ := specResult (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intros; rfl))
  rw [copy, same]

theorem peekOffset (later : List Marker) (stop : Std.U64) :
    ∃ next, core.option.Option.map_or
      (entry.Task.pull.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0Shared1MarkerU64 markerIter)
      later.head? stop () = ok next ∧ next.val = nextByte stop.val later := by
  cases later <;> exact ⟨_, rfl, rfl⟩

theorem pullOutput {s c l xs ms} (r : Reachable c l xs ms s) (fits : UScalar.inBounds .U64 xs.length)
    (cut : Nat) (t : entry.Task) (budget : Std.Usize) (frames out : alloc.vec.Vec entry.Trace)
    (seq : Std.U64) (pending later : List Marker)
    (drain : entry.Task.pull_loop markerIter t.cursor t.channel frames pending =
      ok (t.cursor.offset, seq, out, later))
    (lo : xs.length - c.val ≤ t.cursor.offset.val) (hi : t.cursor.offset.val < xs.length)
    (future : ∀ m ∈ later, t.cursor.offset.val < m.offset.val)
    (allowed : 0 < budget.val) (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + min (t.max_frame.val - 8) budget.val))
    (space : out.val.length < Std.Usize.max) :
    let b := t.cursor.offset
    let d := byteCount xs.length b.val t.max_frame.val budget.val later
    0 < d ∧ ∃ pos fs left extra,
      entry.Task.pull markerIter t (withSplit s cut) frames pending budget =
        ok ((true, fs, left, later), {t with cursor := ⟨pos, seq⟩}) ∧
      pos.val = b.val + d ∧ left.val = budget.val - d ∧ fs.val = out.val ++ extra ∧
      OutputFrames t.channel b ((xs.drop b.val).take d) (beforeWrap xs.length c.val cut b.val) extra := by
  let stop := UScalar.ofNatCore xs.length fits
  have endVal : stop.val = xs.length := UScalar.ofNatCore_val_eq fits
  have count : (withSplit s cut).offset = ok stop := (byteCursors r).2.2.trans (checkedMk fits)
  have overhead := frameLimits.2
  obtain ⟨chunk, sub, chunkVal⟩ := checkedDiff t.max_frame entry.proto.frame.OUTPUT_OFFSET_LEN (by omega)
  have peek := (iteratorView later).2
  obtain ⟨next, map, nextVal⟩ := peekOffset later stop
  rw [endVal] at nextVal
  have ahead : t.cursor.offset.val < next.val := by
    cases later with
    | nil => exact nextVal.symm ▸ hi
    | cons m ms => rw [nextVal]; exact future m (by simp)
  obtain ⟨cap, add, capVal⟩ := checkedSum t.cursor.offset
    (UScalar.cast .U64 (core.cmp.impls.OrdUsize.min chunk budget)) room
    (by rw [castVal, core.cmp.impls.OrdUsize.min_val, chunkVal, overhead])
  let limit := core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min next stop) cap
  let d := byteCount xs.length t.cursor.offset.val t.max_frame.val budget.val later
  have pos : 0 < d := by unfold d byteCount; omega
  have endLimit : limit.val = t.cursor.offset.val + d := by
    unfold limit d byteCount
    rw [core.cmp.impls.OrdU64.min_val, core.cmp.impls.OrdU64.min_val]
    omega
  have read := readSlices r fits cut t.cursor.offset limit
  rw [ite_eq_right (by omega)] at read
  obtain ⟨first, second, slices, bytes, splitLen⟩ := read
  rw [endLimit, Nat.add_sub_cancel_left] at bytes splitLen
  have len := congrArg List.length bytes
  rw [List.length_append, List.length_take, List.length_drop, min_eq_left (by unfold d byteCount; omega)] at len
  have debit : d ≤ budget.val := by unfold d byteCount; omega
  obtain ⟨n, size, nVal⟩ := checkedSum first.len second.len
    (lt_of_le_of_lt debit budget.hBounds) (by rw [Slice.len_val, Slice.len_val]; exact len)
  obtain ⟨left, subtract, leftVal⟩ := checkedDiff budget n (by omega)
  obtain ⟨fs, push, append⟩ := specResult (alloc.vec.Vec.push_spec out
    (entry.Trace.Output t.channel t.cursor.offset ⟨first⟩ ⟨second⟩) space)
  obtain ⟨cursor, advance, cursorVal⟩ := checkedSum t.cursor.offset (UScalar.cast .U64 n)
    limit.hBounds (by rw [castVal, nVal, endLimit])
  rw [endLimit] at cursorVal
  rw [nVal] at leftVal
  have byteLen : ((xs.drop t.cursor.offset.val).take d).length = d := by
    rw [← bytes, List.length_append, len]
  refine ⟨pos, cursor, fs, left, _, ?_, cursorVal, leftVal, append,
    ⟨_, _, rfl, bytes, by rw [byteLen]; exact splitLen⟩⟩
  unfold limit at slices
  have nonzero : budget ≠ 0#usize := by scalar_tac
  simp [entry.Task.pull, count, sub, drain, endVal, not_le.mpr hi, nonzero, peek, map,
    lift, add, slices, core.option.Option.expect, ofOption, size, subtract, entry.encode_output_frame,
    copyBytes, push, advance]

structure Aligned (xs : List Std.U8) (ms : List Recorded) (b a : Nat) : Prop where
  hi : b ≤ xs.length
  valid : a ≤ ms.length
  seen : ∀ m ∈ ms.take a, m.offset ≤ b
  unseen : ∀ m ∈ ms.drop a, b ≤ m.offset

structure Ready (c l : Std.Usize) (xs : List Std.U8) (ms : List Recorded) (b a : Nat) : Prop
    extends Aligned xs ms b a where
  lo : xs.length - c.val ≤ b
  kept : expired (xs.length - c.val) l.val ms ≤ a

structure Retained (c l : Std.Usize) (xs : List Std.U8) (ms : List Recorded) (b a : Nat) : Prop where
  hi : b ≤ xs.length
  valid : a ≤ ms.length
  lo : xs.length - c.val ≤ b
  kept : expired (xs.length - c.val) l.val ms ≤ a

theorem Ready.retained {c l xs ms b a} (h : Ready c l xs ms b a) : Retained c l xs ms b a :=
  ⟨h.hi, h.valid, h.lo, h.kept⟩

theorem retainedMarkers {s c l xs ms} (r : Reachable c l xs ms s) (cut : Nat)
    (b a : Std.U64) (ready : Retained c l xs ms b.val a.val) :
    ∃ pending : List Marker, (withSplit s cut).markers_retained_after a = ok true ∧
      (withSplit s cut).markers_after a = ok pending ∧ pending.map record = ms.drop a.val ∧
      OrderedOffsets pending ∧ Chain (a.val + pending.length) pending := by
  obtain ⟨kept, pending, read, eq, _⟩ := replayMarkers r a ready.valid
  rw [max_eq_left ready.kept] at eq
  rw [decide_eq_true ready.kept] at kept
  refine ⟨pending, kept, read, eq, ?_, ?_⟩
  · have sorted := (recordedOrder r).1.sublist (List.drop_sublist a.val ms)
    rw [← eq, List.pairwise_map] at sorted
    exact sorted
  · have len := congrArg List.length eq
    rw [List.length_map, List.length_drop] at len
    rw [len, Nat.add_sub_of_le ready.valid, ← (historyMarkers r).2.1]
    have g := (historyGood r).1
    rw [markersAfter r, ← chainFilter g] at read
    rw [← ok_injective read]
    exact chainSuffix g (List.drop_suffix ..)

theorem pendingMarkers {s c l xs ms} (r : Reachable c l xs ms s) (cut : Nat)
    (b a : Std.U64) (ready : Ready c l xs ms b.val a.val) :
    ∃ pending : List Marker, (withSplit s cut).markers_retained_after a = ok true ∧
      (withSplit s cut).markers_after a = ok pending ∧ pending.map record = ms.drop a.val ∧
      OrderedOffsets pending ∧ Chain (a.val + pending.length) pending :=
  retainedMarkers r cut b a ready.retained

private theorem splitPending (pending : List Marker) (b : Nat) (order : OrderedOffsets pending) :
    ∃ due later, pending = due ++ later ∧ (∀ m ∈ due, m.offset.val ≤ b) ∧
      ∀ m ∈ later, b < m.offset.val := by
  induction pending with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons m ms ih =>
    obtain ⟨le, sorted⟩ := List.pairwise_cons.mp order
    by_cases h : m.offset.val ≤ b
    · obtain ⟨due, later, rest, dueByCursor, future⟩ := ih sorted
      exact ⟨m :: due, later, by rw [rest, List.cons_append], by simpa [h] using dueByCursor, future⟩
    · refine ⟨[], m :: ms, rfl, by simp, ?_⟩
      have lt := Nat.lt_of_not_le h
      exact List.forall_mem_cons.mpr ⟨lt, fun x hx => lt_of_lt_of_le lt (le x hx)⟩

theorem recordInjective : Function.Injective record := by
  rintro ⟨a, b, k⟩ ⟨c, d, j⟩ h
  simp only [record, Recorded.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, h.2.2]

private theorem advanceReady {c l xs ms b a} {due later : List Marker}
    (ready : Ready c l xs ms b a)
    (history : (due ++ later).map record = ms.drop a)
    (ties : ∀ m ∈ due, m.offset.val = b)
    (sorted : OrderedOffsets later)
    (pos : Nat) (progress : b ≤ pos) (bound : pos ≤ min xs.length (nextByte xs.length later)) :
    Ready c l xs ms pos (a + due.length) ∧ later.map record = ms.drop (a + due.length) := by
  have len := congrArg List.length history
  rw [List.length_map, List.length_append, List.length_drop] at len
  have valid := ready.valid
  have tail : later.map record = ms.drop (a + due.length) := by
    rw [← List.drop_drop, ← history, List.map_append, ← List.length_map (f := record) («as» := due), List.drop_left]
  refine ⟨⟨⟨by omega, by omega, ?_, ?_⟩, ready.lo.trans progress, ready.kept.trans (Nat.le_add_right ..)⟩, tail⟩
  · rw [List.take_add, ← history, List.map_append, ← List.length_map (f := record) («as» := due), List.take_left]
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact (ready.seen m h).trans progress
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact (ties x hx).le.trans progress
  · rw [← tail]
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    change pos ≤ x.offset.val
    cases later with
    | nil => simp at hx
    | cons y ys =>
      have le : pos ≤ y.offset.val := le_trans bound (min_le_right ..)
      rcases List.mem_cons.mp hx with rfl | h
      · exact le
      · exact le.trans ((List.pairwise_cons.mp sorted).1 x h)

private theorem pullStop {s c l xs ms} (r : Reachable c l xs ms s) (fits : UScalar.inBounds .U64 xs.length)
    (cut : Nat) (t : entry.Task) (budget : Std.Usize) (frames out : alloc.vec.Vec entry.Trace)
    (seq : Std.U64) (pending later : List Marker)
    (drain : entry.Task.pull_loop markerIter t.cursor t.channel frames pending =
      ok (t.cursor.offset, seq, out, later))
    (stop : t.cursor.offset.val = xs.length ∨ budget.val = 0) (frame : 8 < t.max_frame.val) :
    entry.Task.pull markerIter t (withSplit s cut) frames pending budget =
      ok ((false, out, budget, later), {t with cursor := ⟨t.cursor.offset, seq⟩}) := by
  have endPos : (withSplit s cut).offset = ok (UScalar.ofNatCore xs.length fits) :=
    (byteCursors r).2.2.trans (checkedMk fits)
  obtain ⟨_, chunk, _⟩ := checkedDiff t.max_frame (8#usize) (by simpa using frame.le)
  rcases stop with he | he
  all_goals simp [entry.Task.pull, endPos, entry.proto.frame.OUTPUT_OFFSET_LEN, chunk, drain, he]

def frameInput (s : entry.stream.Stream) (a : Std.U64) := do
  let markers ← s.markers_after a
  core.iter.traits.iterator.Iterator.peekable.default markerIter markers

theorem retainedTurn {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : entry.Task)
    (budget : Std.Usize) (frames : alloc.vec.Vec entry.Trace)
    (ready : Retained c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + min (t.max_frame.val - 8) budget.val))
    (space : frames.val.length + (ms.length - t.cursor.marker.val) < Std.Usize.max) :
    let b := t.cursor.offset
    let a := t.cursor.marker
    let stream := withSplit s cut
    ∃ due later more fs left pos seq extra,
      frameInput stream a = ok (due ++ later) ∧ (due ++ later).map record = ms.drop a.val ∧
      (∀ m ∈ due, m.offset.val ≤ b.val) ∧ (∀ m ∈ later, b.val < m.offset.val) ∧
      entry.Task.pull markerIter t stream frames (due ++ later) budget =
        ok ((more, fs, left, later), {t with cursor := ⟨pos, seq⟩}) ∧
      fs.val = frames.val ++ due.map (descriptor t.channel) ++ extra ∧
      seq.val = a.val + due.length ∧ b.val ≤ pos.val ∧ pos.val ≤ min xs.length (nextByte xs.length later) ∧
      OrderedOffsets later ∧ Chain ms.length (due ++ later) ∧
      if b.val = xs.length ∨ budget.val = 0 then
        more = false ∧ pos = b ∧ left = budget ∧ extra = []
      else
        let d := byteCount xs.length b.val t.max_frame.val budget.val later
        more = true ∧ 0 < d ∧ pos.val = b.val + d ∧ left.val = budget.val - d ∧
          OutputFrames t.channel b ((xs.drop b.val).take d) (beforeWrap xs.length c.val cut b.val) extra := by
  let b := t.cursor.offset
  let a := t.cursor.marker
  change frames.val.length + (ms.length - a.val) < Std.Usize.max at space
  obtain ⟨pending, _, input, history, sorted, chain⟩ := retainedMarkers r cut b a ready
  obtain ⟨due, later, rfl, dueByCursor, future⟩ := splitPending pending b.val sorted
  have order := (List.pairwise_append.mp sorted).2.1
  have len := congrArg List.length history
  rw [List.length_map, List.length_append, List.length_drop] at len
  obtain ⟨seq, out, drain, number, written⟩ :=
    drainMarkers b a t.channel frames due later dueByCursor future chain (by omega)
  have valid : a.val ≤ ms.length := ready.valid
  rw [show a.val + (due ++ later).length = ms.length by rw [List.length_append]; omega] at chain
  have start : frameInput (withSplit s cut) a = ok (due ++ later) := by
    simp [frameInput, input, (iteratorView _).1]
  have within : t.cursor.offset.val ≤ min xs.length (nextByte xs.length later) := by
    apply le_min ready.hi
    cases later with
    | nil => exact ready.hi
    | cons m ms => exact (future m (by simp)).le
  dsimp only
  by_cases stop : t.cursor.offset.val = xs.length ∨ budget.val = 0
  · refine ⟨due, later, false, out, budget, b, seq, [], start, history, dueByCursor, future,
      pullStop r fits cut t budget frames out seq _ later drain stop frame, by simpa using written,
      number, le_rfl, within, order, chain, ?_⟩
    rw [ite_eq_left stop]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have outSize : out.val.length < Std.Usize.max := by
      rw [written, List.length_append, List.length_map]
      omega
    obtain ⟨positive, pos, fs, left, extra, pull, moved, debit, contents, output⟩ :=
      pullOutput r fits cut t budget frames out seq _ later drain ready.lo (by omega)
        future (by omega) frame room outSize
    have bound : pos.val ≤ min xs.length (nextByte xs.length later) := by
      unfold byteCount at moved
      omega
    refine ⟨due, later, true, fs, left, pos, seq, extra, start, history, dueByCursor, future,
      pull, by rw [contents, written], number, (by omega), bound, order, chain, ?_⟩
    rw [ite_eq_right stop]
    exact ⟨rfl, positive, moved, debit, output⟩

theorem frameStep {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : entry.Task)
    (budget : Std.Usize) (frames : alloc.vec.Vec entry.Trace)
    (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + min (t.max_frame.val - 8) budget.val))
    (space : frames.val.length + (ms.length - t.cursor.marker.val) < Std.Usize.max) :
    let b := t.cursor.offset
    let a := t.cursor.marker
    let stream := withSplit s cut
    ∃ due later more fs left pos seq extra,
      frameInput stream a = ok (due ++ later) ∧ (due ++ later).map record = ms.drop a.val ∧
      (∀ m ∈ due, m.offset.val = b.val) ∧ (∀ m ∈ later, b.val < m.offset.val) ∧
      entry.Task.pull markerIter t stream frames (due ++ later) budget =
        ok ((more, fs, left, later), {t with cursor := ⟨pos, seq⟩}) ∧
      fs.val = frames.val ++ due.map (descriptor t.channel) ++ extra ∧
      seq.val = a.val + due.length ∧ Ready c l xs ms pos.val seq.val ∧
      stream.markers_retained_after seq = ok true ∧ stream.markers_after seq = ok later ∧
      if b.val = xs.length ∨ budget.val = 0 then
        more = false ∧ pos = b ∧ left = budget ∧ extra = []
      else
        let d := byteCount xs.length b.val t.max_frame.val budget.val later
        more = true ∧ 0 < d ∧ pos.val = b.val + d ∧ left.val = budget.val - d ∧
          OutputFrames t.channel b ((xs.drop b.val).take d) (beforeWrap xs.length c.val cut b.val) extra := by
  obtain ⟨due, later, more, fs, left, pos, seq, extra, start, history, le, future, step, pushed,
      number, progress, bound, order, _, result⟩ :=
    retainedTurn r fits cut t budget frames ready.retained frame room space
  have ties (m : Marker) (hm : m ∈ due) : m.offset.val = t.cursor.offset.val := by
    refine le_antisymm (le m hm) (ready.unseen (record m) ?_)
    rw [← history]
    exact List.mem_map_of_mem (List.mem_append_left later hm)
  obtain ⟨good, tail⟩ := advanceReady ready history ties order pos.val progress bound
  rw [← number] at good tail
  obtain ⟨rest, check, after, exactRest, _⟩ := pendingMarkers r cut pos seq good
  have eq := List.map_injective_iff.mpr recordInjective (exactRest.trans tail.symm)
  exact ⟨due, later, more, fs, left, pos, seq, extra, start, history, ties, future, step, pushed,
    number, good, check, eq ▸ after, result⟩

namespace FrameExample

private theorem selection {a b : Nat} {due later : List Marker}
    (eq : (due ++ later).map record = markers.drop a)
    (ties : ∀ m ∈ due, m.offset.val = b) (future : ∀ m ∈ later, b < m.offset.val) :
    let rest := (resizes ++ [third, last]).drop a
    due = rest.filter (fun m => decide (m.offset.val = b)) ∧ due ++ later = rest := by
  unfold markers at eq
  rw [← List.map_drop] at eq
  have same := List.map_injective_iff.mpr recordInjective eq
  dsimp only
  rw [← same, List.filter_append, List.filter_eq_self.mpr (by simpa using ties),
    List.filter_eq_nil_iff.mpr (by simpa using fun m h => (future m h).ne')]
  simp

private def task (b a : Std.U64) : entry.Task := ⟨⟨b, a⟩, 1024#usize, 7#u32⟩

theorem linkedSteps :
    ∃ s fs gs extra, Reachable (8#usize) (4#usize) bytes markers s ∧
      entry.Task.pull markerIter (task (5#u64) (0#u64)) (withSplit s 3)
        (alloc.vec.Vec.new _) (resizes ++ [third, last]) (5#usize) =
          ok ((true, fs, 0#usize, [third, last]), task (10#u64) (2#u64)) ∧
      fs.val = resizes.map (descriptor (7#u32)) ++ extra ∧
      OutputFrames (7#u32) (5#u64) [102#u8, 103#u8, 104#u8, 105#u8, 106#u8] 3 extra ∧
      entry.Task.pull markerIter (task (10#u64) (2#u64)) (withSplit s 3) fs [third, last] (0#usize) =
        ok ((false, gs, 0#usize, [last]), task (10#u64) (3#u64)) ∧
      gs.val = fs.val ++ [descriptor (7#u32) third] := by
  have five : 5 < Std.Usize.max := by scalar_tac
  obtain ⟨s, r⟩ := history
  have fits : UScalar.inBounds .U64 bytes.length := by simp [bytes, UScalar.inBounds]
  have ready : Ready (8#usize) (4#usize) bytes markers 5 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [bytes, markers, resizes, record, third, last, expired, earlier]
  obtain ⟨due, later, more, fs, left, pos, seq, extra, _, eq, ties, future, step, pushed,
      number, next, _, _, result⟩ :=
    frameStep r fits 3 (task (5#u64) (0#u64)) (5#usize) (alloc.vec.Vec.new _)
      (by simpa [task] using ready) (by simp [task]) (by simp [task, UScalar.inBounds])
      (by simp [task, markers, resizes]; scalar_tac)
  obtain ⟨h, h'⟩ := selection eq ties future
  have d : due = resizes := by simpa [task, resizes, third, last] using h
  clear h
  subst due
  have l : later = [third, last] := by simpa [task] using h'
  subst later
  simp [task, resizes] at number
  simp [task, bytes, byteCount, nextByte, third] at result
  obtain ⟨rfl, move, debit, contents⟩ := result
  have bs : pos = 10#u64 := UScalar.eq_of_val_eq (by simpa using move)
  have sm : seq = 2#u64 := UScalar.eq_of_val_eq (by simpa using number)
  have zero : left = 0#usize := UScalar.eq_of_val_eq (by simpa using debit)
  subst pos seq left
  simp [task] at pushed next
  have size : fs.val.length = 3 := by
    obtain ⟨_, _, e, _⟩ := contents
    simp [pushed, resizes, e]
  obtain ⟨d, rest, again, gs, remaining, p, n, extra', _, eq', ties', future', step', pushed',
      number', _, _, _, result'⟩ :=
    frameStep r fits 3 (task (10#u64) (2#u64)) (0#usize) fs
      (by simpa [task] using next) (by simp [task]) (by simp [task, UScalar.inBounds])
      (by simp [size, task, markers, resizes]; exact five)
  obtain ⟨head, restEq⟩ := selection eq' ties' future'
  have first : d = [third] := by simpa [task, resizes, third, last] using head
  clear head
  subst d
  have lastEq : rest = [last] := by simpa [task, resizes] using restEq
  subst rest
  simp [task] at number' result'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result'
  have val : n = 3#u64 := UScalar.eq_of_val_eq (by simpa using number')
  subst n
  exact ⟨s, fs, gs, extra, r, step, pushed, contents, step', by simpa [task] using pushed'⟩

theorem exitStep :
    ∃ s fs, Reachable (8#usize) (4#usize) bytes markers s ∧
      entry.Task.pull markerIter (task (13#u64) (3#u64)) (withSplit s 3)
        (alloc.vec.Vec.new _) [last] (5#usize) = ok ((false, fs, 5#usize, []), task (13#u64) (4#u64)) ∧
      fs.val = [.Json .Exited (7#u32) (.Exited ⟨4#u64, 13#u64, .Code (7#i32)⟩)] := by
  obtain ⟨s, r⟩ := history
  have ready : Ready (8#usize) (4#usize) bytes markers 13 3 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [bytes, markers, resizes, record, third, last, expired, earlier]
  obtain ⟨due, later, more, fs, left, pos, seq, extra, _, eq, ties, future, step, pushed,
      number, _, _, _, result⟩ :=
    frameStep r (by simp [bytes, UScalar.inBounds]) 3 (task (13#u64) (3#u64)) (5#usize)
      (alloc.vec.Vec.new _) (by simpa [task] using ready) (by simp [task])
      (by simp [task, UScalar.inBounds]) (by simp [task, markers, resizes]; scalar_tac)
  obtain ⟨h, h'⟩ := selection eq ties future
  have d : due = [last] := by simpa [task, resizes, last] using h
  clear h
  subst due
  have l : later = [] := by simpa [task, resizes] using h'
  subst later
  simp [task, bytes] at number result
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result
  have sm : seq = 4#u64 := UScalar.eq_of_val_eq (by simpa using number)
  subst seq
  exact ⟨s, fs, r, step, by simpa [task, descriptor, last] using pushed⟩

end FrameExample

import Preflight
import ScopedEntry
import BatchWire

open Aeneas Aeneas.Std Result StreamProof
open V2.Client.Scoped
open alloc.vec ActivationProof

namespace ScopedBatch

structure Served (s : entry.stream.Stream) (h : V2.History)
    (t : entry.activation.Task) (start : entry.proto.message.StreamCursor)
    (stamp : Option String) (budget : Std.Usize) (events : List V2.StreamEvent)
    (finish : V2.Cursor) (after : entry.activation.Task) : Prop where
  batch : ∃ split x y n out,
    let stage := post t y.task
    let complete := V2.Activation.done (status stamp) h.markers.length finish
    x.task = ⟨start, t.max_frame, t.channel⟩ ∧ x.frames.val = [] ∧ x.budget = budget ∧
    frameInput (withSplit s split) start.marker = ok x.pending ∧
    BatchRun (withSplit s split) x y n ∧ y.frames.val.map (event t.channel) = events.map some ∧
    List.Forall₂ (BatchWire.Linked t.channel t.max_frame.val) y.frames.val events ∧
    finish = cursor y.task.cursor ∧
    stage.after ⟨stamp, .Live ⟨withSplit s split⟩, .from [t.id] (by simp; scalar_tac)⟩ y.frames =
      ok (result events.length, {stage with complete, log := out}) ∧
    after = {stage with complete, log := out} ∧
    out.val.map (action t.channel) =
      (V2.Activation.afterPull complete stage.snapshot.isSome events).map some ∧
    (budget = 65536#usize → x.task.fresh (withSplit s split) = ok ((y.frames, y.budget), y.task)) ∧
    y.task.channel = t.channel ∧ y.task.max_frame = t.max_frame
  delivery : h.Serves t.max_frame.val budget.val (cursor start) events finish
  urgent : start.marker.val < h.markers.length →
    ∀ split task, WriterServeProof.pulling task = ⟨start, t.max_frame, t.channel⟩ →
      ∀ now input, WriterServeProof.early task (withSplit s split) now input = ok none

theorem pull {s c k xs ms} (r : Reachable c k xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (t : entry.activation.Task)
    (start : entry.proto.message.StreamCursor) (stamp : Option String) (budget : Std.Usize)
    (ready : Ready c k xs ms start.offset.val start.marker.val)
    (frame : 8 < t.max_frame.val) (upper : t.max_frame.val ≤ 1048576) (room : UScalar.inBounds .U64 (start.offset.val + budget.val))
    (space : ms.length - start.marker.val + min (xs.length - start.offset.val) budget.val < Std.Usize.max) :
    ∃ events finish after, Served s (history xs ms) t start stamp budget events finish after := by
  let work : entry.Task := ⟨start, t.max_frame, t.channel⟩
  have cap : (Vec.new entry.Trace).val.length + (ms.length - start.marker.val) +
      min (xs.length - start.offset.val) budget.val < Std.Usize.max := by simpa
  obtain ⟨pending, y, n, _, read, _, run, _, _, _, _, channel, width, _⟩ :=
    replayBatch r fits s.ring.splitAt work budget (Vec.new _) ready frame room cap
  have bounds : Finality.Bounds c k xs ms ⟨work, Vec.new _, pending, budget⟩ :=
    ⟨⟨ready.hi, ready.valid, ready.lo, ready.kept⟩, frame, room, cap⟩
  obtain ⟨events, out, served, mapFrames, call, translated⟩ := ActivationProof.served r fits bounds
    (genuine.mpr ready.toAligned) read rfl run stamp (.from [t.id] (by simp; scalar_tac)) t
  refine ⟨_, _, _, ⟨⟨_, _, _, _, _, rfl, rfl, rfl, read, run, mapFrames,
    BatchWire.outputs _ mapFrames served.tracked upper, rfl, call, rfl, translated, ?_, channel, width⟩,
    served, ?_⟩⟩
  · rintro rfl
    exact Backedge.fresh read run
  · intro due split task same now input
    simp only [history, List.length_map] at due
    have pos := congrArg entry.Task.cursor same
    have width := congrArg entry.Task.max_frame same
    have offset := congrArg (fun q => q.offset.val) pos
    have marker := congrArg (fun q => q.marker.val) pos
    change task.cursor.offset.val = start.offset.val at offset
    change task.cursor.marker.val = start.marker.val at marker
    change task.max_frame = t.max_frame at width
    apply WriterServeProof.timely r fits split task (by rw [offset]; exact ready.hi)
      (by rw [marker]; exact ready.valid) (by rw [width]; exact frame.le) _ now input
      (.inl (by rw [marker]; exact due))
    simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq, history, V2.History.minimumTail,
      List.length_map, List.countP_map, SnapshotTransferProof.cut, offset, marker]
    exact ⟨ready.lo, ready.kept⟩

theorem Served.state {s h t start stamp budget events stop after}
    (served : Served s h t start stamp budget events stop after) :
    cursor after.cursor = stop ∧ after.channel = t.channel ∧ after.max_frame = t.max_frame ∧
      after.id = t.id ∧ after.complete = V2.Activation.done (status stamp) h.markers.length stop := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pos, _, result, _, _, channel, width⟩ := served.batch
  rw [result]
  exact ⟨pos.symm, channel, width, rfl, rfl⟩

theorem continueAt {s c k xs ms} (r : Reachable c k xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) {t start stamp events stop after}
    (first : Served s (history xs ms) t start stamp 65536#usize events stop after)
    (retained : (cursor start).covers ((history xs ms).minimumTail c.val k.val))
    (frame : 8 < t.max_frame.val) (upper : t.max_frame.val ≤ 1048576)
    (room : UScalar.inBounds .U64 (stop.offset + 65536))
    (space : ms.length - stop.marker + min (xs.length - stop.offset) 65536 < Std.Usize.max) :
    ∃ rest finish next,
      Served s (history xs ms) after after.cursor stamp 65536#usize rest finish next ∧
      (history xs ms).Serves t.max_frame.val 131072 (cursor start) (events ++ rest) finish := by
  obtain ⟨pos, _, width, _⟩ := first.state
  have later : stop.marker ≥ (cursor start).marker := by
    have len := congrArg List.length first.delivery.markers
    have a := first.delivery.origin.2.1
    have b := first.delivery.aligned.2.1
    simp only [List.length_drop, List.length_append] at len
    omega
  have kept : stop.covers ((history xs ms).minimumTail c.val k.val) := by
    simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq] at retained ⊢
    rw [first.delivery.progress]
    exact ⟨retained.1.trans (Nat.le_add_right ..), retained.2.trans later⟩
  rw [← pos] at room space kept
  have nextReady := BatchWire.ready (atCursor := after.cursor) (by rw [pos]; exact first.delivery.aligned) kept
  obtain ⟨rest, finish, next, second⟩ := pull r fits after after.cursor stamp 65536#usize
    nextReady (by rw [width]; exact frame) (by rw [width]; exact upper) room space
  have delivery := second.delivery
  rw [pos, width] at delivery
  exact ⟨rest, finish, next, second, V2.Client.Scoped.join first.delivery delivery⟩

end ScopedBatch

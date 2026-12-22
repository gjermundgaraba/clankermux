import ScopedBatch

open Aeneas Aeneas.Std Result
open OpenProof ScopedEntry V2.Client.Scoped V2.Client.WebMount

namespace ScopedReplace

def Quiet (stream : entry.stream.Stream) (task : entry.activation.Task)
    (taken : SnapshotCapture.Taken) : Prop :=
  let work : entry.Task := ⟨taken.2.1, task.max_frame, task.channel⟩
  8 < task.max_frame.val → UScalar.inBounds .U64 (taken.2.1.offset.val + 65536) →
    ∃ frames, work.fresh (withSplit stream stream.ring.splitAt) = ok ((frames, 65536#usize), work) ∧
      frames.val = []

theorem quiet {s c k xs ms} (r : Reachable c k xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (task : entry.activation.Task)
    (taken : SnapshotCapture.Taken)
    (cut : (SnapshotCapture.observe taken).cursor = (StreamProof.history xs ms).cursor) :
    Quiet s task taken := by
  unfold Quiet
  intro work frame room
  change StreamProof.cursor work.cursor = _ at cut
  have pos : work.cursor.offset.val = xs.length := by
    simpa only [StreamProof.cursor, StreamProof.history, List.length_map, V2.History.cursor] using congrArg V2.Cursor.offset cut
  have seq : work.cursor.marker.val = ms.length := by
    simpa only [StreamProof.cursor, StreamProof.history, List.length_map, V2.History.cursor] using congrArg V2.Cursor.marker cut
  obtain ⟨pending, y, n, read, run, _, called, offset, marker, left, channel, width, _⟩ :=
    Backedge.replay r fits s.ring.splitAt work (by rw [pos, seq]; exact Reconnect.endReady r)
      frame room (by rw [pos, seq]; simp; scalar_tac)
  have state : Finality.Bounds c k xs ms ⟨work, alloc.vec.Vec.new _, pending, 65536#usize⟩ := by
    have ready := Reconnect.endReady r
    rw [← pos, ← seq] at ready
    exact ⟨⟨ready.hi, ready.valid, ready.lo, ready.kept⟩, frame, room,
      by simp [pos, seq]; scalar_tac⟩
  obtain ⟨events, mapped, delivered, _⟩ := StreamProof.batch r fits state
    (StreamProof.genuine.mpr (by rw [pos, seq]; exact (Reconnect.endReady r).toAligned)) read run
  have len := congrArg List.length mapped
  simp only [pos, seq, Nat.sub_self, Nat.min_eq_left (Nat.zero_le _), Nat.add_zero,
    through, List.drop_length, List.filter_nil, List.length_nil] at offset marker left
  have equal : y.task = work := by
    have atCursor : y.task.cursor = work.cursor := by
      have off := UScalar.eq_of_val_eq (offset.trans pos.symm)
      have mk := UScalar.eq_of_val_eq (marker.trans seq.symm)
      exact entry.proto.message.StreamCursor.mk.injEq .. |>.mpr ⟨off, mk⟩
    exact entry.Task.mk.injEq .. |>.mpr ⟨atCursor, width, channel⟩
  have empty : events = [] := by
    have tracked := delivered.tracked
    simp only [equal] at tracked
    exact V2.Client.Scoped.unchanged tracked
  rw [equal, show y.budget = 65536#usize from UScalar.eq_of_val_eq left] at called
  exact ⟨_, called, by simpa [empty] using len⟩

theorem stale {site p t n} (ready : Ready site p t n)
    (clock : String) (sender : Std.U64)
    {l} (live : t.actual.body = .Live l) {c k xs ms} (r : Reachable c k xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length)
    (saved : entry.proto.message.StreamCursor) (prior : saved.marker.val ≤ ms.length)
    (lost : (cursor saved).covers ((StreamProof.history xs ms).minimumTail c.val k.val) = false)
    (before : V2.History) (e : V2.Exit)
    (history : StreamProof.history xs ms = before.mark (.exited e))
    (ended : (Pages.full t.actual).status = .exited) (code : (Pages.full t.actual).exit = some e)
    (bytes : SnapshotCapture.Bytes) {encodes : V2.SnapshotCapture.Encodes} {screen : Nat}
    (image : encodes screen ⟨(Pages.full t.actual).cols, (Pages.full t.actual).rows⟩ (SnapshotCapture.raw bytes))
    (events : List (Notice Nat)) :
    ∃ next, ∃ task : entry.activation.Task, ∃ current taken notice,
      let first := entry.opening.Task.mk task.channel task.cursor none
      Installed site (request site p saved) t n (returned p saved) next task (some saved) current clock sender ∧
      first.start current (some saved) = ok (false, first) ∧
      entry.reconnect.Task.gap ⟨saved, task.max_frame, task.channel⟩
        ⟨withSplit l.stream l.stream.ring.splitAt⟩ = ok .Gap ∧
      entry.snapshot_capture.take ⟨current, 0#u64, ""⟩ bytes = ok taken ∧
      Quiet l.stream task taken ∧
      (SnapshotCapture.observe taken).session.id = p.session ∧
      (SnapshotCapture.observe taken).cursor = (before.mark (.exited e)).cursor ∧
      snapshot screen (SnapshotCapture.observe taken).session = some notice ∧
      follow .watching (notice :: events) =
        (if events.any releases then .detached else .final screen e, false) := by
  have seen : saved.marker.val ≤ t.view.latest := by
    rw [Target.view, live, Pages.history r]
    exact prior
  have closed : t.view.running = false := by simp [Target.view, Target.running, ended]
  obtain ⟨next, task, current, installed⟩ := again ready clock sender closed saved seen
  obtain ⟨_, _, _, start, _⟩ := installed.calls
  let first : entry.opening.Task := ⟨task.channel, task.cursor, none⟩
  have body : current.body = .Live l := by rw [installed.updated]; exact live
  have refused := later body installed.valid r fits first (some saved)
    (by intro v h; cases Option.some.inj h; exact prior)
  simp only [Option.map_some, V2.History.bootstrap, lost, Bool.false_and, Bool.false_eq_true, ite_false] at refused
  obtain ⟨_, _, _, _, _, gap⟩ := StreamProof.select r fits l.stream.ring.splitAt
    ⟨saved, task.max_frame, task.channel⟩ prior
  have stale : (StreamProof.cursor saved).covers
      ((StreamProof.history xs ms).minimumTail c.val k.val) = false := lost
  simp only [stale, Bool.false_eq_true, ite_false] at gap
  obtain ⟨_, taken, call, captured, _⟩ :=
    SnapshotCapture.live (s := ⟨current, 0#u64, ""⟩) body installed.valid r bytes
  have position : (Pages.full current).cursor = (before.mark (.exited e)).cursor := by
    rw [← history]
    change Pages.coords current.body = _
    rw [body, Pages.history r]
    simp [StreamProof.history, V2.History.cursor]
  have same : current.id = p.session := by rw [installed.updated]; exact start.key
  obtain ⟨id, cut, notice, observed, final⟩ :=
    replaced (view := Pages.full current) (screen := screen) (encodes := encodes)
      (V2.SnapshotCapture.coherent (bytes := SnapshotCapture.raw bytes) (by rw [installed.updated]; exact image))
      same position (by rw [installed.updated]; exact ended) (by rw [installed.updated]; exact code) events
  refine ⟨next, task, current, taken, notice, installed, refused, gap, call, ?_⟩
  refine ⟨quiet r fits task taken ?_, ?_⟩
  · rw [captured, history]; exact cut
  · rw [captured]; exact ⟨id, cut, observed, final⟩

end ScopedReplace

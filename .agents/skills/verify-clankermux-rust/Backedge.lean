import StreamProof
open Aeneas Aeneas.Std Result entry.stream

namespace Backedge
set_option maxHeartbeats 2000000
noncomputable section

private abbrev take (xs : List Marker) (a : Std.U64) :=
  core.iter.adapters.peekable.Peekable.next_if markerIter
    (entry.Task.pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0MarkerBool markerIter) xs a

private theorem sameTest :
    entry.Task.drive.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0MarkerBool markerIter =
      entry.Task.pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0MarkerBool markerIter := rfl

private theorem sameMap :
    entry.batch_next.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Shared1MarkerU64 markerIter =
      entry.Task.pull.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0Shared1MarkerU64 markerIter := rfl

def Step (s : entry.stream.Stream) (t : entry.Task) (frames : alloc.vec.Vec entry.Trace)
    (ms : List Marker) (b : Std.Usize) : Prop :=
    entry.Task.batch markerIter t s frames ms b =
    (do
      let ((more, fs, saved, pending), task) ← entry.Task.pull markerIter t s frames ms b
      if more then entry.Task.batch markerIter task s fs pending saved
      else ok ((fs, saved, pending), task))

private theorem noDue (s : entry.stream.Stream) (t : entry.Task) (frames : alloc.vec.Vec entry.Trace)
    (ms : List Marker) (b : Std.Usize) {last : Std.U64} {chunk : Std.Usize}
    (off : s.offset = ok last) (sub : t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN = ok chunk)
    (noneLeft : take ms t.cursor.offset = ok (none, ms)) : Step s t frames ms b := by
  unfold take at noneLeft
  unfold Step
  simp only [entry.Task.batch, entry.Task.drive, entry.Task.pull, off, sub, bind_ok,
    entry.Task.drive_loop, entry.Task.pull_loop]
  conv => lhs; rw [loop.eq_1]
  conv => rhs; rw [loop.eq_1]
  simp [entry.Task.drive_loop.body, entry.Task.pull_loop.body, sameTest, noneLeft,
    (iteratorView ms).2, entry.batch_next, sameMap, entry.Task.batch_read]
  split
  · simp only [bind_ok]; rfl
  split
  · simp only [bind_ok]; rfl
  simp only [Std.bind_assoc]
  iterate 8 refine congrArg (Std.bind _) (funext fun _ => ?_)
  rename_i pair
  cases pair
  simp [sub]

private theorem afterSetup (s : entry.stream.Stream) (t : entry.Task) (frames : alloc.vec.Vec entry.Trace)
    (ms : List Marker) (b : Std.Usize) {last : Std.U64} {chunk : Std.Usize}
    (off : s.offset = ok last) (sub : t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN = ok chunk) :
    Step s t frames ms b := by
  induction ms generalizing t frames with
  | nil => exact noDue _ _ _ _ _ off sub (iteratorTake _ [])
  | cons m ms ih =>
    by_cases due : m.offset.val ≤ t.cursor.offset.val
    · have taken := iteratorTake t.cursor.offset (m :: ms)
      simp only [ite_eq_left due] at taken
      unfold Step
      simp only [entry.Task.batch, entry.Task.drive, entry.Task.pull, off, sub, bind_ok,
        entry.Task.drive_loop, entry.Task.pull_loop]
      conv => lhs; rw [loop.eq_1]
      conv => rhs; rw [loop.eq_1]
      simp [entry.Task.drive_loop.body, entry.Task.pull_loop.body, sameTest, taken]
      iterate 2 refine congrArg (Std.bind _) (funext fun _ => ?_)
      rename_i added
      have more := ih {t with cursor := {t.cursor with marker := m.seq}} added sub
      simpa [Step, entry.Task.batch, entry.Task.drive, entry.Task.pull, off, sub, entry.Task.drive_loop,
        entry.Task.pull_loop, entry.Task.drive_loop.body, entry.Task.pull_loop.body,
        sameTest] using more
    · apply noDue _ _ _ _ _ off sub
      simp [take, iteratorTake, due]

private theorem failed {α : Type} {e : RustEffect.Input} {k : RustEffect.Output e → Result α} :
    ∃ err, Result.vis e k = fail err := by
  cases e with
  | fail err =>
    refine ⟨err, ?_⟩
    rw [fail_eq_vis]
    congr 1
    funext x
    exact PEmpty.elim x

theorem unroll (s : entry.stream.Stream) (t : entry.Task) (frames : alloc.vec.Vec entry.Trace)
    (ms : List Marker) (b : Std.Usize) : Step s t frames ms b := by
  cases off : s.offset with
  | vis e k =>
    obtain ⟨err, h⟩ := failed (e := e) (k := k)
    simp [Step, entry.Task.batch, entry.Task.pull, off.trans h]
  | div => simp [Step, entry.Task.batch, entry.Task.pull, off]
  | ret last =>
    cases sub : t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN with
    | vis e k =>
      obtain ⟨err, h⟩ := failed (e := e) (k := k)
      simp [Step, entry.Task.batch, entry.Task.pull, off, sub.trans h]
    | div => simp [Step, entry.Task.batch, entry.Task.pull, off, sub]
    | ret chunk => exact afterSetup s t frames ms b off sub

private theorem grew {fs fs' : alloc.vec.Vec entry.Trace} {tr : entry.Trace}
    (okPush : fs.push tr = ok fs') : fs.val.length < fs'.val.length := by
  simp only [alloc.vec.Vec.push] at okPush
  split at okPush
  · apply ok_injective at okPush
    subst fs'
    simp
  · simp at okPush

private theorem drain {sc : entry.proto.message.StreamCursor} {ch : Std.U32}
    {ms later : List Marker} {fs fs' : alloc.vec.Vec entry.Trace} {a b : Std.U64}
    (done : entry.Task.pull_loop markerIter sc ch fs ms = ok (a, b, fs', later)) :
    fs.val.length ≤ fs'.val.length := by
  unfold entry.Task.pull_loop at done
  induction ms generalizing sc fs with
  | nil =>
    rw [loop.eq_1] at done
    simp [entry.Task.pull_loop.body, iteratorTake] at done
    exact le_of_eq (congrArg (fun v => v.val.length) done.2.2.1)
  | cons m ms ih =>
    rw [loop.eq_1] at done
    by_cases due : m.offset.val ≤ sc.offset.val
    · simp [entry.Task.pull_loop.body, iteratorTake, due] at done
      obtain ⟨tr, _, rest⟩ := success.mp done
      obtain ⟨added, push, rest⟩ := success.mp rest
      refine le_trans (grew push).le (ih (sc := {sc with marker := m.seq}) ?_)
      simpa [entry.Task.pull_loop.body, iteratorTake] using rest
    · simp [entry.Task.pull_loop.body, iteratorTake, due] at done
      exact le_of_eq (congrArg (fun v => v.val.length) done.2.2.1)

private theorem progress {s x y} (next : Turn s x true y) :
    x.frames.val.length < y.frames.val.length := by
  unfold Turn entry.Task.pull at next
  obtain ⟨last, _, next⟩ := success.mp next
  obtain ⟨chunk, _, next⟩ := success.mp next
  obtain ⟨⟨_, _, _, _⟩, stopped, next⟩ := success.mp next
  have mono := drain stopped
  simp [lift] at next
  split at next
  · simp at next
  split at next
  · simp at next
  obtain ⟨⟨_, _⟩, _, next⟩ := success.mp next
  obtain ⟨_, _, next⟩ := success.mp next
  iterate 2 obtain ⟨_, _, next⟩ := success.mp next
  obtain ⟨⟨_, _⟩, _, next⟩ := success.mp next
  iterate 3 obtain ⟨_, _, next⟩ := success.mp next
  obtain ⟨added, push, next⟩ := success.mp next
  obtain ⟨_, _, next⟩ := success.mp next
  have same : added = y.frames := congrArg (fun p => p.1.2.1) (ok_injective next)
  rw [← same]
  exact lt_of_le_of_lt mono (grew push)

def Finished (s : entry.stream.Stream) (x y : BatchState) :=
  entry.Task.batch markerIter x.task s x.frames x.pending x.budget =
    ok ((y.frames, y.budget, y.pending), y.task)

private theorem advance {s x y more} (h : Turn s x more y) (z : BatchState) :
    Finished s x z ↔ if more then Finished s y z else y = z := by
  have law := unroll s x.task x.frames x.pending x.budget
  unfold Step at law
  unfold Finished
  unfold Turn at h
  rw [law, h]
  cases more
  · cases y; cases z; simp [and_assoc, and_comm]
  · simp

theorem runs {s x z n} (h : BatchRun s x z n) : Finished s x z := by
  induction h with
  | stop h => exact (advance h _).mpr (by simp)
  | more h _ ih => exact (advance h _).mpr (by simpa using ih)

theorem exactRun {s x z} : Finished s x z ↔ ∃ n, BatchRun s x z n := by
  refine ⟨?_, fun ⟨_, h⟩ => runs h⟩
  intro h
  generalize size : Std.Usize.max - x.frames.val.length = fuel
  induction fuel using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    have law := unroll s x.task x.frames x.pending x.budget
    unfold Step at law
    have finished := h
    unfold Finished at h
    rw [law] at h
    obtain ⟨⟨⟨more, frames, budget, pending⟩, task⟩, turn, _⟩ := success.mp h
    let y : BatchState := ⟨task, frames, pending, budget⟩
    change Turn s x more y at turn
    have tail := (advance turn z).mp finished
    cases more
    · have same : y = z := by simpa using tail
      exact ⟨_, same ▸ BatchRun.stop turn⟩
    · have moves := progress turn
      have bounded : y.frames.val.length ≤ Std.Usize.max := by scalar_tac
      obtain ⟨n, rest⟩ := ih (Std.Usize.max - y.frames.val.length) (by omega) (x := y)
        (by simpa using tail) rfl
      exact ⟨_, .more turn rest⟩

private theorem atStart {s : entry.stream.Stream} {t : entry.Task} {pending}
    (input : frameInput s t.cursor.marker = ok pending) :
    entry.Task.fresh t s = (do
      let ((frames, budget, _), z) ←
        entry.Task.batch markerIter t s (alloc.vec.Vec.new _) pending (65536#usize)
      ok ((frames, budget), z)) := by
  obtain ⟨ns, fromStream, peeking⟩ := success.mp input
  rw [(iteratorView ns).1] at peeking
  obtain rfl := ok_injective peeking
  simp [entry.Task.fresh, entry.Task.batch, Std.bind_assoc, fromStream,
    (iteratorView ns).1, (iteratorView ns).2, frameLimits.1]

theorem fresh {s : entry.stream.Stream} {t : entry.Task} {pending y n}
    (input : frameInput s t.cursor.marker = ok pending)
    (run : BatchRun s ⟨t, alloc.vec.Vec.new _, pending, 65536#usize⟩ y n) :
    entry.Task.fresh t s = ok ((y.frames, y.budget), y.task) := by
  have whole := runs run
  simp only [Finished] at whole
  rw [atStart input, whole]
  simp

theorem replay {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : entry.Task)
    (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) 65536 < Std.Usize.max) :
    let b := t.cursor.offset.val
    let a := t.cursor.marker.val
    let d := min (xs.length - b) 65536
    let view := withSplit s cut
    ∃ pending y n, frameInput view t.cursor.marker = ok pending ∧
      BatchRun view ⟨t, alloc.vec.Vec.new _, pending, 65536#usize⟩ y n ∧ n ≤ d + 1 ∧
      entry.Task.fresh t view = ok ((y.frames, y.budget), y.task) ∧
      y.task.cursor.offset.val = b + d ∧
      y.task.cursor.marker.val = a + (through ms a (b + d)).length ∧
      y.budget.val = 65536 - d ∧ y.task.channel = t.channel ∧ y.task.max_frame = t.max_frame ∧
      Ready c l xs ms y.task.cursor.offset.val y.task.cursor.marker.val ∧
      view.markers_after y.task.cursor.marker = ok y.pending ∧
      y.pending.map record = ms.drop y.task.cursor.marker.val ∧
      Consumes t.channel t.max_frame.val b ((xs.drop b).take d) (through ms a (b + d)) y.frames.val := by
  obtain ⟨pending, y, n, extra, input, _, run, count, moved, seq, left, channel, mx,
    valid, remaining, same, sent, ordered⟩ :=
    replayBatch r fits cut t (65536#usize) (alloc.vec.Vec.new _) ready frame
      (by simpa using room) (by simpa [alloc.vec.Vec.new] using space)
  refine ⟨pending, y, n, input, run, count, fresh input run, moved, seq, left, channel, mx,
    valid, remaining, same, ?_⟩
  simpa [sent, alloc.vec.Vec.new] using ordered

theorem fromStart {s : entry.stream.Stream} {t z : entry.Task} {fs b} :
    entry.Task.fresh t s = ok ((fs, b), z) ↔
    ∃ pending later n, frameInput s t.cursor.marker = ok pending ∧
      BatchRun s ⟨t, alloc.vec.Vec.new _, pending, 65536#usize⟩ ⟨z, fs, later, b⟩ n := by
  constructor
  · intro h
    unfold entry.Task.fresh at h
    obtain ⟨_, off, h⟩ := success.mp h
    obtain ⟨_, sub, h⟩ := success.mp h
    obtain ⟨pending, start, h⟩ := success.mp h
    simp [(iteratorView pending).1, (iteratorView pending).2, frameLimits.1] at h
    obtain ⟨⟨⟨frames, left, later⟩, task⟩, driven, same⟩ := success.mp h
    simp at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    have finish : Finished s ⟨t, alloc.vec.Vec.new _, pending, 65536#usize⟩ ⟨task, frames, later, left⟩ := by
      simpa [Finished, entry.Task.batch, off, sub] using driven
    obtain ⟨n, run⟩ := exactRun.mp finish
    exact ⟨pending, later, n, by simp [frameInput, start, (iteratorView pending).1], run⟩
  · rintro ⟨_, _, _, input, run⟩
    exact fresh input run

open StreamProof

theorem serves {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : entry.Task)
    (start : (history xs ms).Genuine (cursor t.cursor))
    (resume : entry.reconnect.resume_session ⟨withSplit s split⟩ t.cursor = ok true)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) 65536 < Std.Usize.max) :
    ∃ fs remaining z events,
      entry.Task.fresh t (withSplit s split) = ok ((fs, remaining), z) ∧
      fs.val.map (event t.channel) = events.map some ∧
      (history xs ms).Serves t.max_frame.val 65536 (cursor t.cursor) events (cursor z.cursor) := by
  obtain ⟨_, y, _, events, _, input, run, _, _, observed, served⟩ :=
    enabled r fits split t start resume frame (65536#usize) (by simpa using room) (by simpa using space)
  exact ⟨_, _, _, events, fresh input run, observed, served⟩

theorem badCap {s : entry.stream.Stream} {t : entry.Task} {last : Std.U64}
    (off : s.offset = ok last) (sub : t.max_frame.val < 8)
    (ms : List Marker) (fs : alloc.vec.Vec entry.Trace) (b : Std.Usize) :
    entry.Task.batch markerIter t s fs ms b = fail .integerOverflow ∧
      entry.Task.fresh t s = fail .integerOverflow := by
  have reject : t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN =
      (fail .integerOverflow : Result Std.Usize) := by
    change UScalar.sub _ _ = _
    simp [UScalar.sub, frameLimits.2, sub]
  simp [entry.Task.batch, entry.Task.fresh, off, reject]

inductive Failed (s : entry.stream.Stream) (e : Error) : BatchState → Prop where
  | stop {x : BatchState} :
      entry.Task.pull markerIter x.task s x.frames x.pending x.budget = fail e → Failed s e x
  | more {x y} : Turn s x true y → Failed s e y → Failed s e x

theorem exactFailure {s e} {x : BatchState} :
    entry.Task.batch markerIter x.task s x.frames x.pending x.budget = fail e ↔ Failed s e x := by
  constructor
  · generalize size : Std.Usize.max - x.frames.val.length = fuel
    induction fuel using Nat.strong_induction_on generalizing x with
    | ind fuel ih =>
      have law := unroll s x.task x.frames x.pending x.budget
      unfold Step at law
      rw [law]
      cases step : entry.Task.pull markerIter x.task s x.frames x.pending x.budget with
      | div => simp
      | vis i k =>
        obtain ⟨err, h⟩ := failed (e := i) (k := k)
        simp only [h, bind_fail, fail.injEq]
        rintro rfl
        exact .stop (step.trans h)
      | ret value =>
        obtain ⟨⟨more, frames, budget, pending⟩, task⟩ := value
        let y : BatchState := ⟨task, frames, pending, budget⟩
        change Turn s x more y at step
        cases more
        · simp
        · have moves := progress step
          have bounded : y.frames.val.length ≤ Std.Usize.max := by scalar_tac
          intro rest
          exact .more step (ih (Std.Usize.max - y.frames.val.length) (by omega) (x := y) rfl
            (by simpa [y] using rest))
  · intro bad
    induction bad with
    | @stop x stop =>
      have law := unroll s x.task x.frames x.pending x.budget
      unfold Step at law
      simp [law, stop]
    | @more x y go _ ih =>
      have law := unroll s x.task x.frames x.pending x.budget
      unfold Step at law
      unfold Turn at go
      simp [law, go, ih]

theorem failureFromStart {s : entry.stream.Stream} {t : entry.Task} {pending e}
    (input : frameInput s t.cursor.marker = ok pending) :
    entry.Task.fresh t s = fail e ↔ Failed s e ⟨t, alloc.vec.Vec.new _, pending, 65536#usize⟩ := by
  rw [atStart input, ← exactFailure]
  cases entry.Task.batch markerIter t s (alloc.vec.Vec.new _) pending (65536#usize) with
  | ret value => obtain ⟨⟨_, _, _⟩, _⟩ := value; simp
  | div => simp
  | vis i k =>
    obtain ⟨err, h⟩ := failed (e := i) (k := k)
    simp [h]

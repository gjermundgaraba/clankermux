import Backedge
import WriterServeProof
import InputProof

open Aeneas Aeneas.Std Result
open StreamProof (cursor)
open V2.Serve V2.SnapshotTransfer SnapshotTransferProof

namespace WriterServeProof

def early (t : transfer.Task) (s : entry.stream.Stream) (now : Nat) (q : input.Session) :
    Result (Option transfer.Pull) := do
  let decision ← entry.reconnect.Task.gap (pulling t) ⟨s⟩
  match decision with
  | .Gap => ok (some .Gap)
  | .Continue =>
    let stop ← s.offset
    let _ ← t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN
    let remaining ← frameInput s t.cursor.marker
    let iter ← core.iter.adapters.peekable.Peekable.peek markerIter remaining
    let deadline ← t.delay now stop (iter.1.map (·.offset)) ⟨q.input_offset⟩
    ok (deadline.map transfer.Pull.Wait)

def request (xs : List Std.U8) (ms : List Recorded) (c l : Std.Usize)
    (t : transfer.Task) (now : Nat) (q : input.Session) : Option Pull :=
  let h := StreamProof.history xs ms
  preflight h (h.minimumTail c.val l.val) (cut t) t.last_output now (InputProof.seen q).offset

theorem preflight {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (pos : t.cursor.offset.val ≤ xs.length) (seq : t.cursor.marker.val ≤ ms.length) (cap : 8 ≤ t.max_frame.val)
    (now : Nat) (q : input.Session) :
    ∃ observed, early t (withSplit s split) now q = ok observed ∧
      observed.map poll = request xs ms c l t now q ∧
      (observed ≠ some .Gap ↔ entry.reconnect.resume_session ⟨withSplit s split⟩
        (pulling t).cursor = ok true) := by
  obtain ⟨_, _, _, _, _, branch⟩ := StreamProof.select r fits split (pulling t) seq
  have view : cursor (pulling t).cursor = cut t := rfl
  rw [view] at branch
  let h := StreamProof.history xs ms
  obtain ⟨_, yes, _, accepts, _, valid, _⟩ := Reconnect.decisions r fits split (pulling t) seq
  have admits : yes = true ↔ (cut t).covers (h.minimumTail c.val l.val) := by
    simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq, h, V2.History.minimumTail,
      StreamProof.history, List.length_map, List.countP_map, cut, pulling, pos, valid, and_true]
    rfl
  by_cases retained : (cut t).covers (h.minimumTail c.val l.val)
  · have limits : Retained c l xs ms t.cursor.offset.val t.cursor.marker.val := by
      simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq,
        h, V2.History.minimumTail, StreamProof.history, List.length_map, List.countP_map, cut] at retained
      exact ⟨pos, seq, retained.1, retained.2⟩
    obtain ⟨_, stop, _, _, off, _, _, endAt, _, _⟩ :=
      replayComplete r fits split t.cursor.offset t.cursor.marker seq
    obtain ⟨pending, _, rest, observed, _, _⟩ := retainedMarkers r split t.cursor.offset t.cursor.marker limits
    have fit : t.cursor.offset.val ≤ stop.val := endAt.symm ▸ pos
    have seen : (pending.head?.map (·.offset)).isSome = decide (t.cursor.marker.val < ms.length) := by
      have len := congrArg List.length observed
      simp only [List.length_map, List.length_drop] at len
      cases pending <;> simp only [List.length_nil, List.length_cons, List.head?_nil,
        List.head?_cons, Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some] at len ⊢
      all_goals symm; apply Bool.eq_iff_iff.mpr; simp; omega
    rw [ite_eq_left retained] at branch
    have enough : entry.proto.frame.OUTPUT_OFFSET_LEN.val ≤ t.max_frame.val := by rw [frameLimits.2]; exact cap
    have validChunk : ∃ chunk, t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN = ok chunk := by
      have bound := Std.Usize.sub_spec enough
      clear * - bound
      cases h : t.max_frame - entry.proto.frame.OUTPUT_OFFSET_LEN <;> simp_all
    obtain ⟨chunk, subtract⟩ := validChunk
    simp only [early, branch, off, subtract, bind_ok,
      show frameInput (withSplit s split) t.cursor.marker = ok pending by
        simp only [frameInput, rest, bind_tc_eq, bind_ok]; exact (iteratorView pending).1,
      (iteratorView pending).2, delay _ _ _ _ _ fit, endAt]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [request, V2.Serve.preflight]
      rw [ite_eq_left retained]
      simp only [StreamProof.history, List.length_map, cut, InputProof.seen, Option.map_map]
      rw [seen]; rfl
    · rw [accepts, admits.mpr retained]
      simp [Option.map_eq_some_iff]
  · rw [ite_eq_right retained] at branch
    refine ⟨some .Gap, by simp [early, branch], ?_, ?_⟩
    · simp [request, V2.Serve.preflight, retained, h, poll]
    · simp [accepts, admits, retained]

theorem timely {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (pos : t.cursor.offset.val ≤ xs.length) (seq : t.cursor.marker.val ≤ ms.length) (cap : 8 ≤ t.max_frame.val)
    (kept : (cut t).covers ((StreamProof.history xs ms).minimumTail c.val l.val))
    (now : Nat) (q : input.Session)
    (urgent : t.cursor.marker.val < ms.length ∨
      ∃ p, (InputProof.seen q).offset = some p ∧ t.cursor.offset.val ≤ p ∧ p < xs.length) :
    early t (withSplit s split) now q = ok none := by
  obtain ⟨observed, seen, exactStep, _⟩ := preflight r fits split t pos seq cap now q
  have skip : request xs ms c l t now q = none := by
    apply V2.Serve.urgent _ _ _ _ _ _ kept
    simpa only [cut, StreamProof.history, List.length_map] using urgent
  rw [skip, Option.map_eq_none_iff] at exactStep
  exact exactStep ▸ seen

theorem echo {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (seq : t.cursor.marker.val ≤ ms.length) (cap : 8 ≤ t.max_frame.val)
    (kept : (cut t).covers ((StreamProof.history xs ms).minimumTail c.val l.val))
    (q : input.Session) (live : input.Live) (running : q.body = .Live live) (active : q.exited_at = none)
    (bytes : InputProof.Bytes) (done : Option Nat) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ p, live.pty = some p → InputProof.observed p.input.tx accept)
    (accepted : V2.Input.attempt (InputProof.endpoint live) accept (InputProof.data bytes done) = .ok ())
    (data : bytes.val ≠ []) (lo : t.cursor.offset.val ≤ live.stream.offset.val)
    (hi : live.stream.offset.val < xs.length) :
    ∃ result after, q.queue_input bytes done = ok (result, after) ∧
      InputProof.result true result = some (.ok ()) ∧
      ∀ now (current : input.Session), current.input_offset = after.input_offset →
        early t (withSplit s split) now current = ok none := by
  obtain ⟨result, after, call, same, _⟩ := InputProof.queue q live running active bytes done accept sent
  simp only [V2.Input.enqueue, accepted, Prod.map, Prod.mk.injEq, id_eq] at same
  refine ⟨result, after, call, same.1, fun now current unchanged => ?_⟩
  apply timely r fits split t (by omega) seq cap kept
  have observed : (InputProof.seen current).offset = (InputProof.seen after).offset :=
    congrArg (Option.map UScalar.val) unchanged
  refine .inr ⟨_, ?_, lo, hi⟩
  rw [observed, same.2]
  simp [V2.Input.note, InputProof.data, InputProof.octets, data]

def openTurn (w : writer.Writer) (t : transfer.Task) (close : Close)
    (s : entry.stream.Stream) (now : Nat) (q : input.Session) := do
  let (step, u) ← before w t close
  match step with
  | .Poll =>
    let p ← early u s now q
    match p with
    | some result => after w u result false false
    | none => ok (.Poll, u)
  | step => ok (step, u)

theorem dispatch {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (pos : t.cursor.offset.val ≤ xs.length) (seq : t.cursor.marker.val ≤ ms.length) (cap : 8 ≤ t.max_frame.val)
    (w : writer.Writer) (close : Close) (now : Nat) (q : input.Session) (room : RoomForHistory t) :
    openTurn w t close (withSplit s split) now q =
      match beforePull (closing close) (V2.Writer.paused w.queued.val) (pending t) with
      | some step => perform t step
      | none => match request xs ms c l t now q with
        | none => ok (.Poll, t)
        | some result => perform t (afterPull (pending t) result false t.cursor.offset.val) := by
  unfold openTurn
  rw [gate]
  cases which : beforePull (closing close) (V2.Writer.paused w.queued.val) (pending t) with
  | none =>
    obtain ⟨p, call, view, _⟩ := preflight r fits split t pos seq cap now q
    rw [← view]
    cases p <;> simp [call, branch w t _ false false room, V2.Writer.closed]
  | some step =>
    have types : (∃ e, step = .stop e) ∨ step = .awaitDrain ∨ step = .history := by
      unfold beforePull at which
      split at which
      · exact .inl ⟨_, (Option.some.inj which).symm⟩
      · split_ifs at which <;> simp_all
    rcases types with ⟨_, rfl⟩ | rfl | rfl
    · simp [perform]
    · simp [perform]
    · cases snap : t.snapshot with
      | none => simp [perform, (inactive t snap 0#usize 0).1]
      | some p =>
        obtain ⟨good, bounds, space⟩ := room p snap
        obtain ⟨_, _, _, call, _⟩ := chunk t p snap good bounds space
        simp [perform, call]

theorem awake {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (start : (StreamProof.history xs ms).Genuine (cut t))
    (now : Nat) (q : input.Session) (admitted : request xs ms c l t now q = none)
    (w : writer.Writer) (eligibleTurn : eligible w t)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) 65536 < Std.Usize.max) :
    let stream := withSplit s split
    ∃ pending y n,
      let x : BatchState := ⟨pulling t, alloc.vec.Vec.new _, pending, 65536#usize⟩
      openTurn w t (.Err .Empty) stream now q = ok (.Poll, t) ∧
      (pulling t).fresh stream = ok ((y.frames, y.budget), y.task) ∧
      Finality.Bounds c l xs ms x ∧ frameInput stream t.cursor.marker = ok pending ∧
      BatchRun stream x y n ∧ n ≤ min (xs.length - t.cursor.offset.val) 65536 + 1 := by
  have aligned := StreamProof.genuine.mp start
  obtain ⟨observed, seen, matchStep, accept⟩ :=
    preflight r fits split t aligned.hi aligned.valid (by omega) now q
  rw [admitted, Option.map_eq_none_iff] at matchStep
  subst observed
  obtain ⟨pending, y, n, _, bounds, input, run, steps, _⟩ :=
    StreamProof.enabled r fits split (pulling t) start (accept.mp (by decide)) frame (65536#usize)
      room space
  refine ⟨pending, y, n, ?_, Backedge.fresh input run, bounds, input, run, steps⟩
  simp [openTurn, (allowed eligibleTurn).1, seen]

end WriterServeProof

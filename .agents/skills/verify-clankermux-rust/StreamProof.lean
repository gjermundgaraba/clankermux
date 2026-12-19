import Finality
import Native
import V2.Stream

open Aeneas Aeneas.Std Result entry.stream
namespace StreamProof

def byte (v : Std.U8) : UInt8 := UInt8.ofBitVec v.bv

def exit : entry.proto.message.Exit → V2.Exit
  | .Code x => .code x.val
  | .Signal s => .signal s

def kind : MarkerKind → V2.MarkerKind
  | .Resized cols rows => .resized cols.val rows.val
  | .Exited status => .exited (exit status)

def marker (m : Recorded) : V2.Marker := ⟨m.seq, m.offset, kind m.kind⟩

theorem bytes_preserved {a b : Std.U8} (eq : byte a = byte b) : a = b := by
  have h : a.val = b.val := congrArg UInt8.toNat eq
  scalar_tac

theorem markers_preserved {a b} (eq : marker a = marker b) : a = b := by
  cases a with
  | mk i x k =>
    cases b with
    | mk j y l =>
      simp only [marker, V2.Marker.mk.injEq] at eq
      obtain ⟨rfl, rfl, eq⟩ := eq
      congr 1
      cases k <;> cases l <;> simp [kind] at eq
      · obtain ⟨h, g⟩ := eq
        congr 1 <;> scalar_tac
      · congr 1
        rename_i a b
        cases a <;> cases b <;> simp [exit] at eq
        · congr 1
          scalar_tac
        · exact congrArg _ eq

def history (xs : List Std.U8) (ms : List Recorded) : V2.History :=
  ⟨xs.map byte, ms.map marker⟩

def cursor (c : entry.proto.message.StreamCursor) : V2.Cursor := ⟨c.offset.val, c.marker.val⟩

def event (ch : Std.U32) : entry.Trace → Option V2.StreamEvent
  | .Output c offset left right =>
    if c = ch then some (.output offset.val ((left.val ++ right.val).map byte)) else none
  | .Json .Resized c (.Resized r) =>
    if c = ch then some (.marker ⟨r.seq.val, r.offset.val, .resized r.cols.val r.rows.val⟩) else none
  | .Json .Exited c (.Exited e) =>
    if c = ch then some (.marker ⟨e.seq.val, e.offset.val, .exited (exit e.exit)⟩) else none
  | _ => none

theorem tag (ch : Std.U32) (f : entry.Trace) :
    (event ch f).map V2.StreamEvent.tag = Finality.project ch f := by
  cases f with
  | Output c _ _ _ => by_cases h : c = ch <;> simp [event, Finality.project, V2.StreamEvent.tag, h]
  | Json t c b =>
    cases b <;> cases t <;> try rfl
    all_goals by_cases h : c = ch <;> simp [event, Finality.project, V2.StreamEvent.tag, h]

theorem genuine {xs ms} {b a : Nat} :
    (history xs ms).Genuine ⟨b, a⟩ ↔ Aligned xs ms b a := by
  simp only [V2.History.Genuine, history, List.length_map, ← List.map_take,
    ← List.map_drop, List.forall_mem_map, marker]
  exact ⟨fun ⟨hi, valid, seen, unseen⟩ => ⟨hi, valid, seen, unseen⟩,
    fun p => ⟨p.hi, p.valid, p.seen, p.unseen⟩⟩

theorem storage {s c l xs ms} (r : Reachable c l xs ms s) :
    let h := history xs ms
    let lost := h.minimumTail c.val l.val
    s.start.val = lost.offset ∧ s.latest_seq.val = h.cursor.marker ∧
    s.ring.items.map byte = h.bytes.drop lost.offset ∧
    s.markers.items.map (marker ∘ record) = h.markers.drop lost.marker := by
  obtain ⟨_, start, bytes⟩ := historyBytes r
  obtain ⟨_, latest, records⟩ := historyMarkers r
  simp only [history, V2.History.minimumTail, V2.History.cursor, List.length_map,
    List.countP_map, start, latest, bytes, ← List.map_drop, ← List.map_map, records]
  exact ⟨trivial, trivial, trivial, rfl⟩

theorem cut {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) :
    ∃ live, entry.reconnect.Session.cursor ⟨⟨s⟩⟩ = ok live ∧
      cursor live = (history xs ms).cursor ∧ (history xs ms).Genuine (cursor live) := by
  obtain ⟨live, call, pos, seq⟩ := Reconnect.liveCursor r fits
  refine ⟨live, call, by simp [cursor, history, V2.History.cursor, pos, seq], genuine.mpr ?_⟩
  rw [pos, seq]
  exact (Reconnect.endReady r).toAligned

theorem select {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : entry.Task)
    (valid : t.cursor.marker.val ≤ ms.length) :
    let h := history xs ms
    let lost := h.minimumTail c.val l.val
    let stream := withSplit s split
    ∃ yes live, entry.reconnect.resume_session ⟨stream⟩ t.cursor = ok yes ∧
      entry.reconnect.Session.cursor ⟨⟨s⟩⟩ = ok live ∧
      h.bootstrap lost (some (cursor t.cursor)) =
        (if yes then .resume (cursor t.cursor) else .snapshot (cursor live)) ∧
      entry.reconnect.Task.gap t ⟨stream⟩ =
        ok (if (cursor t.cursor).covers lost then entry.reconnect.Pull.Continue else .Gap) := by
  obtain ⟨_, yes, _, called, _, exactYes, gap⟩ := Reconnect.decisions r fits split t valid
  obtain ⟨live, call, eq, _⟩ := cut r fits
  refine ⟨yes, live, called, call, ?_, ?_⟩
  · rw [eq]
    simp only [V2.History.bootstrap, Bool.and_eq_true, V2.Cursor.covers, decide_eq_true_eq,
      exactYes, history, V2.History.minimumTail, List.length_map, List.countP_map, cursor, valid, and_true]
    rfl
  · rw [gap]
    simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq, history, V2.History.minimumTail,
      List.length_map, List.countP_map, cursor]
    rfl

private theorem recordEvent (ch : Std.U32) (m : Marker) :
    event ch (descriptor ch m) = some (.marker (marker (record m))) := by
  cases k : m.kind <;> simp [descriptor, event, marker, record, kind, k]

theorem observe {ch limit b xs ms fs} (used : Consumes ch limit b xs ms fs)
    {a : Nat} (numbers : Native.Numbered a ms) :
    ∃ events, fs.map (event ch) = events.map some ∧
      V2.track limit ⟨b,a⟩ events = some ⟨b + xs.length, a + ms.length⟩ ∧
      events.flatMap V2.StreamEvent.payload = xs.map byte ∧
      events.flatMap V2.StreamEvent.records = ms.map marker := by
  induction used generalizing a with
  | done => exact ⟨[], rfl, rfl, rfl, rfl⟩
  | marker m tied _ ih =>
    rw [Native.Numbered] at numbers
    obtain ⟨tail, h, tr, payload, records⟩ := ih numbers.2
    refine ⟨.marker (marker (record m)) :: tail, by simp [h, recordEvent], ?_, ?_, ?_⟩
    · have seq : m.seq.val = a + 1 := numbers.1
      simp only [V2.track, marker, record, tied, seq, and_self, ↓reduceIte, tr, List.length_cons]
      congr 2
      omega
    · simp [V2.StreamEvent.payload, payload]
    · simp [V2.StreamEvent.records, records]
  | @output off xs ms fs left right pos bounded _ ih =>
    obtain ⟨tail, h, tr, payload, records⟩ := ih numbers
    refine ⟨.output off.val ((left.val ++ right.val).map byte) :: tail,
      by simp [event, h], ?_, ?_, ?_⟩
    · simp only [V2.track, List.length_map, pos, bounded, and_self, ↓reduceIte, tr]
      simp only [List.length_append, Nat.add_assoc]
    · simp [V2.StreamEvent.payload, payload]
    · simp [V2.StreamEvent.records, records]

private theorem splitDue {ms : List Recorded} (sorted : ms.Pairwise (fun a b => a.offset ≤ b.offset))
    (finish : Nat) :
    let due := ms.filter fun m => decide (m.offset ≤ finish)
    ms = due ++ ms.drop due.length ∧ ∀ m ∈ ms.drop due.length, finish < m.offset := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp sorted
    by_cases le : m.offset ≤ finish
    · simpa [le] using ih ordered
    · have future : ∀ n ∈ m :: ms, finish < n.offset := by
        rw [List.forall_mem_cons]
        exact ⟨by omega, fun n h => lt_of_lt_of_le (by omega) (later n h)⟩
      have no : (m :: ms).filter (fun n => decide (n.offset ≤ finish)) = [] :=
        List.filter_eq_nil_iff.mpr fun n hn => by simp [Nat.not_le_of_lt (future n hn)]
      simp only [no, List.length_nil, List.drop_zero, List.nil_append]
      exact ⟨trivial, future⟩

theorem batch {s c l xs ms split x y n} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (bounds : Finality.Bounds c l xs ms x)
    (start : (history xs ms).Genuine (cursor x.task.cursor))
    (input : frameInput (withSplit s split) x.task.cursor.marker = ok x.pending)
    (run : BatchRun (withSplit s split) x y n) :
    ∃ events, (y.frames.val.drop x.frames.val.length).map (event x.task.channel) = events.map some ∧
      (history xs ms).Serves x.task.max_frame.val x.budget.val
        (cursor x.task.cursor) events (cursor y.task.cursor) ∧
      y.task.channel = x.task.channel ∧ y.task.max_frame = x.task.max_frame := by
  have ready : Ready c l xs ms x.task.cursor.offset.val x.task.cursor.marker.val :=
    ⟨genuine.mp start, bounds.retained.lo, bounds.retained.kept⟩
  obtain ⟨pending, z, _, fresh, init, _, chain, _, pos, seq, _, ch, limit, next, _, _, out, used⟩ :=
    replayBatch r fits split x.task x.budget x.frames ready bounds.frame bounds.room bounds.space
  have same := ok_injective (init.symm.trans input)
  subst pending
  obtain ⟨rfl, _⟩ := batchUnique run chain
  obtain ⟨q, _, _, eq, sorted, nums⟩ := pendingMarkers r split _ _ ready
  let b := x.task.cursor.offset.val
  let a := x.task.cursor.marker.val
  let d := min (xs.length - b) x.budget.val
  have numbered : Native.Numbered a (through ms a (b + d)) := by
    unfold through
    rw [← eq]
    exact Native.consecutive nums sorted _
  obtain ⟨events, obs, steps, bytes, records⟩ := observe used numbered
  obtain ⟨part, after⟩ := splitDue ((recordedOrder r).1.sublist (List.drop_sublist a ms)) (b + d)
  refine ⟨events, by rw [out, List.drop_left, obs], ⟨⟨start, genuine.mpr next.toAligned, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ch, limit⟩
  · rw [List.length_take, List.length_drop, min_eq_left (min_le_left ..)] at steps
    unfold cursor
    rw [pos, seq]
    exact steps
  · simp only [history, cursor, pos, bytes, ← List.map_drop, ← List.map_append, ← List.drop_drop,
      List.take_append_drop]
  · simp only [history, cursor, seq, records, ← List.map_drop, ← List.map_append, ← List.drop_drop]
    exact congrArg (List.map marker) part
  · simpa only [cursor, history, List.length_map] using pos
  · simp only [history, cursor, seq, pos, ← List.map_drop, ← List.drop_drop, List.forall_mem_map, marker]
    exact after
inductive Segment (c l : Std.Usize) (origin : entry.stream.Stream)
    (bytes : List Std.U8) (records : List Recorded) (start : entry.Task) :
    entry.stream.Stream → List Std.U8 → List Recorded → entry.Task → List (List entry.Trace) → Prop where
  | first : Segment c l origin bytes records start origin bytes records start []
  | write {s xs ms t batches chunk u} :
      Segment c l origin bytes records start s xs ms t batches →
      Finality.Running ms → s.append chunk = ok u →
      Segment c l origin bytes records start u (xs ++ chunk.val) ms t batches
  | mark {s xs ms t batches k u} :
      Segment c l origin bytes records start s xs ms t batches →
      Finality.Running ms → s.add_marker k = ok u →
      Segment c l origin bytes records start u xs (ms ++ [⟨ms.length + 1, xs.length, k⟩]) t batches
  | pull {s xs ms x y n batches split} :
      Segment c l origin bytes records start s xs ms x.task batches →
      UScalar.inBounds .U64 xs.length → Finality.Bounds c l xs ms x →
      frameInput (withSplit s split) x.task.cursor.marker = ok x.pending →
      BatchRun (withSplit s split) x y n →
      Segment c l origin bytes records start s xs ms y.task
        (batches ++ [y.frames.val.drop x.frames.val.length])

theorem Segment.prepend {c l s xs ms t u ys ns v batches rest}
    (p : Segment c l s xs ms t u ys ns v batches) (tail : Finality.Replay c l u ys ns v rest) :
    Finality.Replay c l s xs ms t (batches ++ rest) := by
  induction p generalizing rest with
  | first => exact tail
  | write _ running call ih => exact ih (.append running call tail)
  | mark _ running call ih => exact ih (.mark running call tail)
  | pull _ fits bounds input run ih =>
    rw [List.append_assoc]
    exact ih (.pull fits bounds input run tail)

theorem segment {c l s xs ms} {t : entry.Task} {u ys ns v batches}
    (r : Reachable c l xs ms s)
    (start : (history xs ms).Genuine (cursor t.cursor))
    (p : Segment c l s xs ms t u ys ns v batches) :
    Reachable c l ys ns u ∧
      v.channel = t.channel ∧ v.max_frame = t.max_frame ∧
      ∃ events, batches.flatten.map (event t.channel) = events.map some ∧
        (history ys ns).Delivers t.max_frame.val (cursor t.cursor) events (cursor v.cursor) := by
  induction p with
  | first => exact ⟨r, rfl, rfl, [], rfl, start, start, rfl, rfl, rfl⟩
  | @write u ys ns v batches chunk w _ _ call ih =>
    obtain ⟨prev, channel, limit, events, paired, served⟩ := ih
    have step : history (ys ++ chunk.val) ns = (history ys ns).write (chunk.val.map byte) := by
      simp [history, V2.History.write]
    rw [step]
    exact ⟨prev.append call, channel, limit, events, paired, served.write _⟩
  | @mark u ys ns v batches k w _ _ call ih =>
    obtain ⟨prev, channel, limit, events, paired, served⟩ := ih
    have step : history ys (ns ++ [⟨ns.length + 1, ys.length, k⟩]) = (history ys ns).mark (kind k) := by
      simp [history, V2.History.mark, marker]
    rw [step]
    exact ⟨prev.add call, channel, limit, events, paired, served.mark _⟩
  | pull _ fits bounds input run ih =>
    obtain ⟨prev, channel, limit, events, paired, served⟩ := ih
    obtain ⟨fresh, obs, step, ch, frame⟩ := batch prev fits bounds served.aligned input run
    rw [channel] at obs
    rw [limit] at step
    exact ⟨prev, ch.trans channel, frame.trans limit, events ++ fresh,
      by simp [paired, obs], served.append step.toDelivers⟩

theorem replay {c l s xs ms} {t : entry.Task} {u ys ns v batches}
    (r : Reachable c l xs ms s) (legal : Finality.Legal xs ms)
    (start : (history xs ms).Genuine (cursor t.cursor))
    (p : Segment c l s xs ms t u ys ns v batches) :
    ∃ events, batches.flatten.map (event t.channel) = events.map some ∧
      (history ys ns).Delivers t.max_frame.val (cursor t.cursor) events (cursor v.cursor) ∧
      V2.validStream (events.map V2.StreamEvent.tag) := by
  obtain ⟨_, _, _, events, paired, delivered⟩ := segment r start p
  obtain ⟨obs, projected, valid, _⟩ :=
    Finality.replayFinality r legal (by simpa using p.prepend .stop : Finality.Replay c l s xs ms t batches)
  have same := congrArg (List.map (Option.map V2.StreamEvent.tag)) paired
  simp only [List.map_map, Function.comp_def, tag, projected, Option.map_some] at same
  have equal : obs = events.map V2.StreamEvent.tag := by
    apply (List.map_injective_iff (f := @some V2.StreamFrame)).mpr (fun _ _ h => Option.some.inj h)
    simpa [List.map_map, Function.comp_def] using same
  exact ⟨events, paired, delivered, equal ▸ valid⟩
theorem enabled {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : entry.Task)
    (start : (history xs ms).Genuine (cursor t.cursor))
    (resume : entry.reconnect.resume_session ⟨withSplit s split⟩ t.cursor = ok true)
    (frame : 8 < t.max_frame.val)
    (budget : Std.Usize)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + budget.val))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) budget.val < Std.Usize.max) :
    ∃ pending y n events,
      let x : BatchState := ⟨t, alloc.vec.Vec.new _, pending, budget⟩
      Finality.Bounds c l xs ms x ∧
      frameInput (withSplit s split) t.cursor.marker = ok pending ∧
      BatchRun (withSplit s split) x y n ∧
      n ≤ min (xs.length - t.cursor.offset.val) budget.val + 1 ∧
      y.task.max_frame = t.max_frame ∧
      y.frames.val.map (event t.channel) = events.map some ∧
      (history xs ms).Serves t.max_frame.val budget.val (cursor t.cursor) events (cursor y.task.cursor) := by
  have aligned := genuine.mp start
  have retained := Finality.admitted (t := t) r fits split aligned.valid resume
  have ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val :=
    ⟨aligned, retained.lo, retained.kept⟩
  obtain ⟨pending, y, n, _, input, _, run, steps, _⟩ :=
    replayBatch r fits split t budget (alloc.vec.Vec.new _) ready frame room (by simpa using space)
  have bounds : Finality.Bounds c l xs ms ⟨t, alloc.vec.Vec.new _, pending, budget⟩ :=
    ⟨retained, frame, room, by simpa using space⟩
  obtain ⟨events, paired, serves, _, limit⟩ := batch r fits bounds start input run
  exact ⟨pending, y, n, events, bounds, input, run, steps, limit, by simpa using paired, serves⟩

namespace Example

private def beginTask : entry.Task := ⟨⟨0#u64, 0#u64⟩, 1048576#usize, 7#u32⟩

theorem reconnect :
    ∃ s live y n pending events, Reachable (5#usize) (1#usize)
        [104#u8, 101#u8, 108#u8, 108#u8, 111#u8] [⟨1, 5, .Exited (.Code 7#i32)⟩] s ∧
      entry.reconnect.Session.cursor ⟨⟨s⟩⟩ = ok live ∧ cursor live = ⟨5,1⟩ ∧
      entry.reconnect.resume_session ⟨withSplit s 2⟩ beginTask.cursor = ok true ∧
      frameInput (withSplit s 2) beginTask.cursor.marker = ok pending ∧
      BatchRun (withSplit s 2) ⟨beginTask, alloc.vec.Vec.new _, pending, 65536#usize⟩ y n ∧
      cursor y.task.cursor = ⟨5,1⟩ ∧
      y.frames.val.map (event beginTask.channel) = events.map some ∧
      V2.StreamExample.ended.Serves 1048576 65536 ⟨0,0⟩ events ⟨5,1⟩ ∧
      events.flatMap V2.StreamEvent.payload = [104,101,108,108,111] ∧
      events.flatMap V2.StreamEvent.records = [⟨1,5,.exited (.code 7)⟩] := by
  let bytes := [104#u8, 101#u8, 108#u8, 108#u8, 111#u8]
  obtain ⟨stream, init⟩ := constructSuccess 5#usize 1#usize
  obtain ⟨written, put⟩ := appendSuccess (.start init) (Slice.from bytes (by simp [bytes]; scalar_tac))
    (by simp [bytes, UScalar.inBounds]) (by simp [bytes]; scalar_tac)
  have fits : UScalar.inBounds .U64 bytes.length := by simp [bytes, UScalar.inBounds]
  obtain ⟨s, finish⟩ := markerSuccess ((Reachable.start init).append put) (.Exited (.Code 7#i32))
    fits (by simp [UScalar.inBounds]) (by scalar_tac)
  have r := ((Reachable.start init).append put).add finish
  obtain ⟨yes, live, resume, get, chosen, _⟩ := select r fits 2 beginTask (by simp [beginTask])
  obtain ⟨other, get', pos, _⟩ := cut r fits
  have same := ok_injective (get'.symm.trans get)
  subst other
  have passes : yes = true := by
    cases yes
    · rw [pos] at chosen
      contradiction
    · rfl
  subst yes
  obtain ⟨pending, y, n, events, _, input, run, _, _, paired, serves⟩ :=
    enabled r fits 2 beginTask V2.StreamExample.reconnect.2.2.2.1 resume (by decide) 65536#usize
      (by simp [beginTask, UScalar.inBounds])
      (by simp [beginTask, bytes]; scalar_tac)
  change V2.StreamExample.ended.Serves 1048576 65536 ⟨0,0⟩ events _ at serves
  obtain ⟨endPos, data, ms⟩ := serves.all
    (by simp [V2.StreamExample.ended, V2.History.mark]) (by decide)
  rw [endPos] at serves
  exact ⟨s, live, y, n, pending, events, r, get, pos, resume, input, run, endPos, paired, serves, data, ms⟩

end Example
theorem extend {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (t : entry.Task)
    (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length + xs.length < Std.Usize.max)
    (enough : xs.length - t.cursor.offset.val ≤ 65536)
    (split : Nat) :
    ∃ (u : entry.Task) (frames : List entry.Trace), cursor u.cursor = (history xs ms).cursor ∧ u.max_frame = t.max_frame ∧
      ∀ {origin bytes records start batches}, Segment c l origin bytes records start s xs ms t batches →
        Segment c l origin bytes records start s xs ms u (batches ++ [frames]) := by
  obtain ⟨_, yes, _, resume, _, accept, _⟩ := Reconnect.decisions r fits split t ready.valid
  have trueYes := accept.mpr ⟨⟨ready.lo, ready.kept⟩, ready.hi⟩
  subst yes
  obtain ⟨pending, y, _, events, bounds, input, run, _, limit, _, served⟩ :=
    enabled r fits split t (genuine.mpr ready.toAligned) resume frame 65536#usize room (by omega)
  have bounded : ∀ m ∈ (history xs ms).markers, m.offset ≤ (history xs ms).bytes.length := by
    simp only [history, List.forall_mem_map, marker, List.length_map]
    exact (recordedOrder r).2
  obtain ⟨pos, _⟩ := served.all bounded (by simpa [history, cursor] using enough)
  exact ⟨y.task, _, pos, limit, fun p => Segment.pull p fits bounds input run⟩

namespace Example

theorem growing :
    ∃ s mid u t first second v, entry.stream.Stream.new (2#usize) (2#usize) = ok s ∧
      Segment (2#usize) (2#usize) s [] [] beginTask mid [0#u8] [⟨1, 1, .Resized 80#u16 24#u16⟩]
        v [first] ∧ cursor v.cursor = ⟨1, 1⟩ ∧
      Segment (2#usize) (2#usize) mid [0#u8] [⟨1, 1, .Resized 80#u16 24#u16⟩] v u [0#u8, 255#u8]
        [⟨1, 1, .Resized 80#u16 24#u16⟩, ⟨2, 2, .Exited (.Signal "TERM")⟩] t [second] ∧
      Segment (2#usize) (2#usize) s [] [] beginTask u [0#u8, 255#u8]
        [⟨1, 1, .Resized 80#u16 24#u16⟩, ⟨2, 2, .Exited (.Signal "TERM")⟩] t [first, second] ∧
      cursor t.cursor = ⟨2, 2⟩ ∧
      ∃ events : List V2.StreamEvent, (first ++ second).map (event beginTask.channel) = events.map some ∧
        events.flatMap V2.StreamEvent.payload = [0, 255] ∧
        events.flatMap V2.StreamEvent.records =
          [⟨1, 1, .resized 80 24⟩, ⟨2, 2, .exited (.signal "TERM")⟩] ∧
        V2.validStream (events.map V2.StreamEvent.tag) := by
  obtain ⟨s, init⟩ := constructSuccess 2#usize 2#usize
  obtain ⟨a, zero⟩ := appendSuccess (.start init)
    (Slice.from [0#u8] (by scalar_tac)) (by simp [UScalar.inBounds]) (by scalar_tac)
  obtain ⟨b, resize⟩ := markerSuccess ((Reachable.start init).append zero) (.Resized 80#u16 24#u16)
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  have one := ((Reachable.start init).append zero).add resize
  obtain ⟨t, first, pos, frame, pull⟩ := extend one (by simp [UScalar.inBounds]) beginTask
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [beginTask, expired, earlier]) (by decide)
    (by simp [UScalar.inBounds, beginTask]) (by simp; scalar_tac) (by decide) 1
  obtain ⟨c, ff⟩ := appendSuccess one
    (Slice.from [255#u8] (by scalar_tac)) (by simp [UScalar.inBounds])
    (by change UScalar.inBounds .Usize 2; scalar_tac)
  obtain ⟨u, done⟩ := markerSuccess (one.append ff) (.Exited (.Signal "TERM"))
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  have two := (one.append ff).add done
  have h := congrArg V2.Cursor.offset pos
  have g := congrArg V2.Cursor.marker pos
  simp [history, V2.History.cursor, cursor] at h g
  obtain ⟨v, second, last, _, pull'⟩ := extend two (by simp [UScalar.inBounds]) t
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier, h, g])
    (by rw [frame]; decide) (by simp [h, UScalar.inBounds]) (by simp; scalar_tac) (by simp [h]) 1
  have firstSegment := pull (start := beginTask)
    (.mark (.write .first (by simp [Finality.Running]) zero) (by simp [Finality.Running]) resize)
  have secondSegment := pull' (start := t) (.mark (.write .first
    (by simp [Finality.Running]) ff) (by simp [Finality.Running]) done)
  have seg := pull' (.mark (.write firstSegment (by simp [Finality.Running]) ff)
    (by simp [Finality.Running]) done)
  obtain ⟨events, paired, served, valid⟩ :=
    replay (.start init) (by simp [Finality.Legal]) (by simp [V2.History.Genuine, history, cursor, beginTask]) seg
  rw [last] at served
  exact ⟨s, b, u, v, first, second, t, init, firstSegment, pos, secondSegment, seg, last, events,
    by simpa using paired, served.complete.1, served.complete.2, valid⟩

end Example

end StreamProof

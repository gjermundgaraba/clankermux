import Beginning
import WriterServeProof

open Aeneas Aeneas.Std Result
open V2.Serve V2.SnapshotTransfer SnapshotTransferProof Beginning
namespace WriterServeProof

def rescan (t : transfer.Task) : transfer.Task :=
  {t with completed := false, last_output := none}

theorem missed {s c k xs ms} (history : Reachable c k xs ms s) (size : UScalar.inBounds .U64 xs.length)
    (t : transfer.Task) (split : Nat) (seq : t.cursor.marker.val ≤ ms.length)
    (loss : (cut t).covers ((StreamProof.history xs ms).minimumTail c.val k.val) = false)
    (w : writer.Writer) (h : eligible w t) (room : RoomForHistory t) :
    before w t (.Err .Empty) = ok (.Poll, t) ∧
    entry.reconnect.Task.gap (pulling t) ⟨withSplit s split⟩ = ok .Gap ∧
    after w t .Gap false false =
      if t.snapshot.any (·.after_gap) then ok (.Stop (.Frame (.Error .TooSlow "")), t)
      else ok (.Recover (some t.cursor.offset), t) := by
  obtain ⟨_, _, _, _, _, gap⟩ := StreamProof.select history size split (pulling t) seq
  obtain ⟨before, after⟩ := recoveryGate w t h room false false
  exact ⟨before, by rw [gap, show StreamProof.cursor (pulling t).cursor = cut t from rfl, loss]; rfl, after⟩

structure ObservationAt where
  handle : Std.U64
  state : entry.snapshot_capture.Session

def ObservationAt.read (locked : ObservationAt) (shared : Std.U64) : Option entry.snapshot_capture.Session :=
  if locked.handle = shared then some locked.state else none

def Held (shared : Std.U64) (first second : ObservationAt) :=
  first.handle = shared ∧ second.handle = shared ∧
  first.state.observed.id = second.state.observed.id

theorem distinctHandles (first second : ObservationAt) (different : first.handle ≠ second.handle) :
    ∀ shared, ¬Held shared first second := by
  intro shared
  exact fun same => different (same.1.trans same.2.1.symm)

abbrev GapCall := transfer.proto.frame.FrameType × Std.U32 × transfer.proto.message.Gap

def gapAttempt (ch : Std.U32) : Option GapCall → Option Attempt
  | some (.Gap, channel, gap) =>
    if ch = channel then some (.gap gap.from.val gap.to.val) else none
  | _ => none

def header (ch : Std.U32) (packet : entry.opening.Task) : Option Frame :=
  match packet.packet with
  | some (.Attached, channel, a) =>
    if ch = channel then a.snapshot_bytes.map fun n => .attached ⟨a.offset.val, a.marker.val⟩ n.val
    else none
  | _ => none

def attempts (t : transfer.Task) (gap : Option GapCall) (ad : entry.opening.Task)
    (rest : List Observation) : List (Option Attempt) :=
  gapAttempt t.channel gap ::
    (header t.channel ad :: rest.map (project t.channel)).map (Option.map Attempt.frame)

theorem observedPrefix {i : Image} {limit frames fromOffset trace}
    (complete : Complete i limit frames)
    (calls : trace = (recovery fromOffset i frames).map some)
    (seen : List Attempt) (pre : seen.map some <+: trace)
    (stopped : Attempt.frame .done ∉ seen) :
    seen = [] ∨ ∃ fs, seen = Attempt.gap fromOffset i.cut.offset :: fs.map Attempt.frame ∧
      (fs = [] ∨ fs.head? = some (.attached i.cut i.bytes.length)) ∧
      List.IsPrefix (fs.flatMap Frame.payload) i.bytes ∧
      ((Frame.ready ∉ fs ∧ ∀ e, Frame.stream e ∉ fs) ∨ ∃ n, InFlight i limit fs n) := by
  rw [calls] at pre
  obtain ⟨actual, subset, eq⟩ := List.prefix_map_iff.mp pre
  have same : seen = actual := List.map_inj_right (fun _ _ => Option.some.inj) |>.mp eq
  subst actual
  exact V2.Serve.interrupted complete subset stopped

theorem recoverLive (w : writer.Writer) (old : transfer.Task) (x : SnapshotCapture.Taken)
    (shared : Std.U64) (initial later : ObservationAt) (held : Held shared initial later)
    {source} (origin : initial.state.observed.body = .Live source)
    {a k xs ms} (history : Reachable a k xs ms source.stream) (size : UScalar.inBounds .U64 xs.length)
    (seq : old.cursor.marker.val ≤ ms.length) (pos : old.cursor.offset.val ≤ xs.length)
    (expired : (cut old).covers ((StreamProof.history xs ms).minimumTail a.val k.val) = false)
    {live} (body : later.state.observed.body = .Live live)
    (validView : Pages.Valid later.state.observed) {ys ns} (growth : Reconnect.Grows source.stream xs ms live.stream ys ns)
    {bytes : Bytes} (take : entry.snapshot_capture.take later.state bytes = ok x)
    {encodes : V2.SnapshotCapture.Encodes} {screen}
    (image : encodes screen ⟨(Pages.full later.state.observed).cols, (Pages.full later.state.observed).rows⟩
      (SnapshotCapture.raw bytes))
    (h : eligible w old) (prior : RoomForHistory old) (loss : old.snapshot.any (·.after_gap) = false)
    (room : Room x.1.slice 10#usize) (valid : readyEnd (octets x.1.val) ≠ none)
    (positive : 0 < old.max_frame.val)
    (fits : x.1.val.length + min old.max_frame.val 65536 ≤ Std.Usize.max)
    (space : old.writer.val.length + x.1.val.length + 3 ≤ Std.Usize.max) :
    let s := initial.state.observed
    let fresh := later.state
    let view := Pages.full fresh.observed
    let gap := some old.cursor.offset
    let c := SnapshotCapture.observe x
    let next := rescan old
    before w old (.Err .Empty) = ok (.Poll, old) ∧
    entry.reconnect.Task.gap (pulling old) ⟨source.stream⟩ = ok .Gap ∧
    after w old .Gap false false = ok (.Recover gap, old) ∧
    initial.read shared = some initial.state ∧ later.read shared = some later.state ∧
    entry.snapshot_capture.Session.live s = ok (some source) ∧
    entry.snapshot_capture.request fresh = ok (some (s.id, fresh.revision)) ∧
    (StreamProof.history ys ns).Genuine c.cursor ∧
    (∀ clock : Nat → Std.U64,
      entry.snapshot_capture.Task.reset ⟨old.completed, old.last_output.map clock⟩ =
        ok ⟨next.completed, next.last_output.map clock⟩) ∧
    ∃ (r : Std.Usize) (n : Std.U64) (packet : entry.opening.Task) (u : transfer.Task),
      transfer.boundary x.1 = ok (.Ok r) ∧
      old.gap_frame gap (SnapshotCapture.atCut next x).cursor =
        ok (some (.Gap, old.channel, ⟨old.cursor.offset, x.2.1.offset⟩)) ∧
      old.cursor.offset.val ≤ x.2.1.offset.val ∧
      transfer.advertise x.1 (SnapshotCapture.atCut next x).cursor x.2.2 =
        ok ((SnapshotCapture.atCut next x).cursor, x.2.2, some n) ∧
      (task next).send_attached x.2.1 x.2.2 (some n) = ok packet ∧
      packet = sending old x.2.1 x.2.2 (some n) ∧ n.val = c.bytes.length ∧
      c.cursor = view.cursor ∧ c.session = view.view false ∧
      (resumed next packet).begin x.1 r gap = ok u ∧
      u.completed = false ∧ u.last_output = none ∧
      cut u = c.cursor ∧
      (∀ stream zs os, Reconnect.Grows live.stream ys ns stream zs os →
        UScalar.inBounds .U64 zs.length →
        (cut u).covers ((StreamProof.history zs os).minimumTail a.val k.val) = false →
        ∀ later : writer.Writer, later.over_high_water = ok false →
          before later u (.Err .Empty) = ok (.Poll, u) ∧
          entry.reconnect.Task.gap (pulling u) ⟨stream⟩ = ok .Gap ∧
          after later u .Gap false false = ok (.Stop (.Frame (.Error .TooSlow "")), u)) ∧
      (∃ raw, Served u raw) ∧
      ∀ raw, Served u raw →
        ∃ frames, Complete (c.image r.val) old.max_frame.val frames ∧
          attempts old (some (.Gap, old.channel, ⟨old.cursor.offset, x.2.1.offset⟩)) packet
              ((u.writer.val.drop old.writer.val.length).map Sum.inl ++ raw) =
            (recovery old.cursor.offset.val (c.image r.val) frames).map some ∧
          frames.flatMap Frame.payload = c.bytes ∧
          encodes screen ⟨c.session.cols, c.session.rows⟩ c.bytes := by
  intro s fresh view gap c next
  obtain ⟨first, last, sid⟩ := held
  obtain ⟨_, missedCall, _⟩ := missed history size old source.stream.ring.splitAt seq expired w h prior
  obtain ⟨latest, extend⟩ := Reconnect.growth history (Reconnect.endReady history) growth
  obtain ⟨request, y, observed, aligned, genuine⟩ := SnapshotCapture.live body validView latest bytes
  obtain rfl := ok_injective (take.symm.trans observed)
  have captured : V2.SnapshotCapture.Coherent encodes screen view c := by
    unfold c
    rw [aligned]
    exact V2.SnapshotCapture.coherent image
  have endpoint : c.cursor = ⟨ys.length, ns.length⟩ := by
    rw [captured.position]
    change Pages.coords later.state.observed.body = _
    rw [body, Pages.history latest]
  have forward : old.cursor.offset.val ≤ x.2.1.offset.val := by
    change old.cursor.offset.val ≤ c.cursor.offset
    rw [endpoint]
    exact pos.trans extend.hi
  obtain ⟨before, after, r, n, u, scan, ad, begin, sameCut, again⟩ :=
    restart w old (SnapshotCapture.atCut next x) x.1 x.2.2 h prior loss room valid positive fits space
  obtain ⟨r', n', packet, u', scan', ad', emit, sent, count, seen, new, done, cleared, _, finite, all⟩ :=
    handoff old ⟨false, none⟩ x gap captured room valid positive fits space
  obtain rfl := core.result.Result.Ok.inj (ok_injective (scan.symm.trans scan'))
  obtain rfl := Option.some.inj (Prod.mk.inj (Prod.mk.inj (ok_injective (ad.symm.trans ad'))).2).2
  subst packet
  obtain rfl := ok_injective (begin.symm.trans new)
  refine ⟨before, missedCall, after,
    by simp [ObservationAt.read, first], by simp [ObservationAt.read, last],
    by simp [s, entry.snapshot_capture.Session.live, origin], by unfold s; rw [sid]; exact request, genuine, fun _ => SnapshotCapture.reset _, r, n, _, _, scan, rfl, forward, ad, emit, rfl, count,
    captured.position, seen, new, done, cleared, sameCut, ?_, finite, ?_⟩
  case refine_2 =>
    intro raw served
    obtain ⟨frames, legal, projected, exactBytes, encoding⟩ := all raw served
    refine ⟨frames, legal, ?_, exactBytes, encoding⟩
    unfold attempts
    have seenCursor : c.session.cursor = c.cursor := by rw [seen, captured.position]; rfl
    rw [show header old.channel (sending (capturedState old ⟨false, none⟩) x.2.1 x.2.2 (some n)) =
      some (Frame.attached c.session.cursor n.val) by rw [seenCursor]; simp [header, sending, capturedState]; rfl]
    change some (Frame.attached c.session.cursor n.val) ::
        (((u.writer.val.drop old.writer.val.length).map Sum.inl ++ raw).map (project old.channel)) =
      frames.map some at projected
    rw [projected]
    simp [gapAttempt, recovery, List.map_map, Function.comp_def]
    rfl
  intro stream zs os writes small lost later idle
  obtain ⟨current, valid⟩ := Reconnect.growth latest (Reconnect.endReady latest) writes
  have markers : (pulling u).cursor.marker.val ≤ os.length := by
    change (cut u).marker ≤ os.length
    rw [sameCut, show cut (SnapshotCapture.atCut next x) = c.cursor by rfl, endpoint]
    exact valid.valid
  obtain ⟨_, _, _, _, _, gapCall⟩ := StreamProof.select current small stream.ring.splitAt (pulling u) markers
  obtain ⟨prior, refuse⟩ := again later idle
  rw [show StreamProof.cursor (pulling u).cursor = cut u from rfl, lost] at gapCall
  exact ⟨prior, gapCall, refuse⟩

namespace Example

private def marker (cols : Std.U16) := entry.stream.MarkerKind.Resized cols 24#u16
private def writer : writer.Writer := ⟨1024#usize, 262144#usize⟩
private def old : transfer.Task :=
  ⟨7#u32, ⟨0#u64,0#u64⟩, 1024#usize, none, alloc.vec.Vec.new _, false, false, none⟩

theorem repeated (bytes : Bytes) (room : Room bytes.slice 10#usize)
    (valid : readyEnd (octets bytes.val) ≠ none) (space : bytes.val.length + 1024 ≤ Std.Usize.max) :
    let replacement := {old with cursor := ⟨0#u64,2#u64⟩}
    ∃ s a b c d r fresh,
      entry.stream.Stream.new 1#usize 1#usize = ok s ∧
      s.add_marker (marker 80#u16) = ok a ∧ a.add_marker (marker 81#u16) = ok b ∧
      b.add_marker (marker 80#u16) = ok c ∧ c.add_marker (marker 81#u16) = ok d ∧
      before writer old (.Err .Empty) = ok (.Poll, old) ∧
      entry.reconnect.Task.gap (pulling old) ⟨b⟩ = ok .Gap ∧
      after writer old .Gap false false = ok (.Recover (some 0#u64), old) ∧
      (entry.reconnect.Session.mk ⟨b⟩).cursor = ok (pulling replacement).cursor ∧
      transfer.boundary bytes = ok (.Ok r) ∧
      replacement.begin bytes r (some 0#u64) = ok fresh ∧ cut fresh = ⟨0, 2⟩ ∧
      before writer fresh (.Err .Empty) = ok (.Poll, fresh) ∧
      entry.reconnect.Task.gap (pulling fresh) ⟨d⟩ = ok .Gap ∧
      after writer fresh .Gap false false = ok (.Stop (.Frame (.Error .TooSlow "")), fresh) := by
  intro replacement
  obtain ⟨s, init⟩ := constructSuccess 1#usize 1#usize
  have start := Reachable.start init
  have fits : UScalar.inBounds .U64 ([] : List Std.U8).length := by simp [UScalar.inBounds]
  obtain ⟨a, one⟩ := markerSuccess start (marker 80#u16) fits (by simp [UScalar.inBounds])
    (by simp only [expired, earlier, List.countP_nil, List.length_nil]; scalar_tac)
  obtain ⟨b, two⟩ := markerSuccess (start.add one) (marker 81#u16) fits (by simp [UScalar.inBounds])
    (by simp [expired, earlier]; scalar_tac)
  have half := (start.add one).add two
  obtain ⟨c, three⟩ := markerSuccess half (marker 80#u16) fits (by simp [UScalar.inBounds])
    (by simp [expired, earlier]; scalar_tac)
  obtain ⟨d, four⟩ := markerSuccess (half.add three) (marker 81#u16) fits (by simp [UScalar.inBounds])
    (by simp [expired, earlier]; scalar_tac)
  obtain ⟨first, loss, boot⟩ := missed half fits old b.ring.splitAt (by decide) (by rfl)
    writer (by rfl) (by simp [RoomForHistory, old])
  obtain ⟨cursor, live, pos, seq⟩ := Reconnect.liveCursor half fits
  have atCut : cursor = (pulling replacement).cursor := by
    cases cursor
    exact congrArg₂ entry.proto.message.StreamCursor.mk (UScalar.eq_of_val_eq pos) (UScalar.eq_of_val_eq seq)
  rw [atCut] at live
  obtain ⟨_, _, r, _, fresh, scan, _, begin, cutEq, repeatedLoss⟩ :=
    restart writer old replacement bytes () (by rfl) (by simp [RoomForHistory, old]) rfl room valid
      (by decide) space (by change 0 + bytes.val.length + 3 ≤ _; omega)
  have position : cut fresh = ⟨0,2⟩ := cutEq
  obtain ⟨_, _, _, _, _, gap⟩ := StreamProof.select ((half.add three).add four) fits d.ring.splitAt
    (pulling fresh) (by change (cut fresh).marker ≤ _; rw [position]; decide)
  rw [show StreamProof.cursor (pulling fresh).cursor = cut fresh from rfl, position] at gap
  obtain ⟨again, stop⟩ := repeatedLoss writer (by rw [WriterProof.pause]; rfl)
  exact ⟨s, a, b, c, d, r, fresh, init, one, two, three, four, first, loss, boot, live, scan, begin,
    position, again, gap, stop⟩

end Example
end WriterServeProof

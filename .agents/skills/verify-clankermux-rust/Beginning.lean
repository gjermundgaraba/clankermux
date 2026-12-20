import SnapshotCaptureTransfer
import OpenProof

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer
open SnapshotTransferProof

namespace Beginning

def task (t : transfer.Task) : entry.opening.Task :=
  ⟨t.channel, ⟨t.cursor.offset, t.cursor.marker⟩, none⟩

def resumed (t : transfer.Task) (x : entry.opening.Task) : transfer.Task :=
  {t with cursor := ⟨x.cursor.offset, x.cursor.marker⟩}

def sending (t : transfer.Task) (x : entry.proto.message.StreamCursor)
    (s : entry.proto.message.Session) (n : Option Std.U64) : entry.opening.Task :=
  ⟨t.channel, x, some (.Attached, t.channel, ⟨x.offset, x.marker, s.cols, s.rows, s, n⟩)⟩

def capturedState (t : transfer.Task) (a : entry.snapshot_capture.Task) : transfer.Task :=
  {t with completed := a.done, last_output := a.last_output.map UScalar.val}

theorem parked (t : transfer.Task) (old : entry.snapshot_capture.Task)
    {s : entry.snapshot_capture.Session} {p} (body : s.observed.body = .Parked p)
    (valid : Pages.Valid s.observed) (bytes : SnapshotCapture.Bytes)
    {encodes : V2.SnapshotCapture.Encodes} {screen : Nat}
    (image : encodes screen ⟨(Pages.full s.observed).cols, (Pages.full s.observed).rows⟩
      (SnapshotCapture.raw bytes)) :
    ∃ reset state x, old.reset = ok reset ∧
      reset.read_park s (.Ok (.Ok bytes)) = ok (.Ok x, state) ∧
      capturedState t state = {t with completed := true, last_output := none} ∧
      V2.SnapshotCapture.Coherent encodes screen (Pages.full s.observed) (SnapshotCapture.observe x) := by
  obtain ⟨x, read, cut⟩ := SnapshotCapture.parked ⟨false, none⟩ body valid bytes
  exact ⟨_, _, x, SnapshotCapture.reset old, read, rfl,
    V2.SnapshotCapture.parkImage cut _ _ rfl rfl image⟩

theorem handoff (before : transfer.Task) (state : entry.snapshot_capture.Task) (x : SnapshotCapture.Taken) (gap : Option Std.U64)
    {encodes screen view} (captured : V2.SnapshotCapture.Coherent encodes screen view (SnapshotCapture.observe x))
    (room : Room x.1.slice 10#usize) (valid : readyEnd (octets x.1.val) ≠ none)
    (positive : 0 < before.max_frame.val)
    (fits : x.1.val.length + min before.max_frame.val 65536 ≤ Std.Usize.max)
    (space : before.writer.val.length + x.1.val.length + 3 ≤ Std.Usize.max) :
    let t := capturedState before state
    ∃ (r : Std.Usize) (n : Std.U64) (packet : entry.opening.Task) (u : transfer.Task),
      let cut := SnapshotCapture.observe x
      transfer.boundary x.1 = ok (.Ok r) ∧
      transfer.advertise x.1 ⟨x.2.1.offset, x.2.1.marker⟩ x.2.2 =
        ok (⟨x.2.1.offset, x.2.1.marker⟩, x.2.2, some n) ∧
      (task t).send_attached x.2.1 x.2.2 (some n) = ok packet ∧
      packet = sending t x.2.1 x.2.2 (some n) ∧
      n.val = cut.bytes.length ∧ cut.session = view.view false ∧
      (resumed t packet).begin x.1 r gap = ok u ∧
      u.completed = state.done ∧ u.last_output = state.last_output.map UScalar.val ∧
      (∃ (w : transfer.Writer) (pieces : List (Slice Std.U8)),
        u = {resumed t packet with writer := w, snapshot := some ⟨x.1, r, 0#usize, gap.isSome⟩} ∧
        w.val = t.writer.val ++ pieces.map (SnapshotTransferProof.packet .Snapshot t.channel) ++
          [SnapshotTransferProof.packet .SnapshotReady t.channel emptyBytes] ∧
        w.val.length ≤ t.writer.val.length + r.val + 1 ∧
        Started (cut.image r.val) t.max_frame.val (startFrames cut.cursor n.val pieces)) ∧
      (∃ raw, Served u raw) ∧
      ∀ raw, Served u raw →
        ∃ frames, Complete (cut.image r.val) t.max_frame.val frames ∧
          some (Frame.attached cut.session.cursor n.val) ::
            (((u.writer.val.drop t.writer.val.length).map Sum.inl ++ raw).map
              (project t.channel)) = frames.map some ∧
          frames.flatMap Frame.payload = cut.bytes ∧
          encodes screen ⟨cut.session.cols, cut.session.rows⟩ cut.bytes := by
  intro t
  rcases SnapshotCapture.handoff t x gap captured room positive fits space with
    ⟨bad, _⟩ | ⟨r, n, u, _, scan, ad, length, viewEq, call, finite, all⟩
  · change Server.boundary (octets x.1.val) = .error .internal at bad
    unfold Server.boundary at bad
    split at bad
    · contradiction
    · contradiction
  · obtain ⟨k, m, w, pieces, scan', ad', started, written, count, legal⟩ := start (SnapshotCapture.atCut t x) x.1 x.2.2 gap
      room valid positive (by change before.writer.val.length + x.1.val.length < _; omega)
    have eq : k = r := by cases ok_injective (scan'.symm.trans scan); rfl
    subst k
    have advertised : m = n :=
      Option.some.inj (congrArg (fun z => z.2.2) (ok_injective (ad'.symm.trans ad)))
    subst m
    have same := ok_injective (call.symm.trans started)
    subst u
    exact ⟨r, n, _, _, scan, ad, OpenProof.attached (task t) .., rfl, length, viewEq, call, rfl, rfl,
      ⟨w, pieces, rfl, written, count, legal⟩, finite, all⟩

end Beginning

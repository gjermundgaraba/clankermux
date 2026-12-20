import Together
import Beginning
import Accepted

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer SnapshotTransferProof
open Beginning

namespace WriterServeProof

def waiting (x : SnapshotCapture.Taken) (r : Std.Usize) : transfer.PendingSnapshot :=
  ⟨x.1, r, 0#usize, false⟩

theorem retained {c k xs ms stream} (reach : Reachable c k xs ms stream)
    (x : SnapshotCapture.Taken) (r : Std.Usize) (t : transfer.Task)
    (install : cut t = (SnapshotCapture.observe x).cursor)
    (current : cut t = ⟨xs.length, ms.length⟩) (reset : t.last_output = none)
    (active : t.snapshot = some (waiting x r)) (safe : RoomForHistory t)
    (frame : 8 < t.max_frame.val)
    {s ys ns} (growth : Reconnect.Grows stream xs ms s ys ns)
    (fits : UScalar.inBounds .U64 ys.length)
    (kept : (SnapshotCapture.observe x).cursor.covers ((StreamProof.history ys ns).minimumTail c.val k.val))
    (room : UScalar.inBounds .U64 (xs.length + 65536))
    (space : ns.length - ms.length + min (ys.length - xs.length) 65536 < Std.Usize.max)
    (id : Std.U64) (stamp : Option String) (viewers : alloc.vec.Vec Std.U64)
    (now chargedAt : Nat) (q : input.Session) (w : writer.Writer)
    (low : w.over_high_water = ok false) (load tx : Bool) :
    Serviced t (waiting x r) (withSplit s s.ring.splitAt) ys ns id stamp viewers now chargedAt q w load tx := by
  obtain ⟨later, aligned⟩ := Reconnect.growth reach (Reconnect.endReady reach) growth
  have genuine : (StreamProof.history ys ns).Genuine (cut t) := current.symm ▸ StreamProof.genuine.mpr aligned
  have enabled : eligible w t := by
    have paused := ok_injective ((WriterProof.pause w).symm.trans low)
    simp [eligible, V2.Serve.beforePull, paused, pending, active, waiting, Server.historyDue]
  have admits : request ys ns c k t now q = none := by
    simp [request, V2.Serve.preflight, install, kept, reset, Server.burstDeadline]
  have pos : t.cursor.offset.val = xs.length := congrArg V2.Cursor.offset current
  have seq : t.cursor.marker.val = ms.length := congrArg V2.Cursor.marker current
  exact turn later fits s.ring.splitAt t genuine now q admits w enabled frame
    (by rw [pos]; exact room) (by rw [pos, seq]; exact space)
    id stamp viewers _ active safe chargedAt load tx

def seed (a : entry.activation.Task) : transfer.Task :=
  ⟨a.channel, ⟨a.cursor.offset, a.cursor.marker⟩, a.max_frame, none, alloc.vec.Vec.new _, false, a.finished, none⟩

def readers (s : entry.pages.Session) : alloc.vec.Vec Std.U64 :=
  .from (s.attached.val.map (·.id)) (by simp)

def ReadyPrefix (u : transfer.Task) (x : SnapshotCapture.Taken) (r : Std.Usize) : Prop :=
  ∃ chunks,
    u.writer.val = chunks.map (packet .Snapshot u.channel) ++ [packet .SnapshotReady u.channel emptyBytes] ∧
    Started ((SnapshotCapture.observe x).image r.val) u.max_frame.val
      (startFrames (cut u) x.1.val.length chunks)

def NextPage (t : transfer.Task) (x : SnapshotCapture.Taken) (r : Std.Usize)
    (c k : Std.Usize) (s : entry.stream.Stream) (xs : List Std.U8) (ms : List Recorded) (id : Std.U64) :=
  ∀ {later : entry.pages.Session} {live : entry.pages.Live} {ys ns},
    later.body = .Live live → later.id = x.2.2.id → Reconnect.Grows s xs ms live.stream ys ns →
    UScalar.inBounds .U64 ys.length →
    (SnapshotCapture.observe x).cursor.covers ((StreamProof.history ys ns).minimumTail c.val k.val) →
    UScalar.inBounds .U64 (xs.length + 65536) →
    ns.length - ms.length + min (ys.length - xs.length) 65536 < Std.Usize.max →
    ∀ (now chargedAt : Nat) (q : input.Session) (w : writer.Writer), w.max_frame = t.max_frame →
      w.over_high_water = ok false → ∀ load tx,
        Serviced t (waiting x r) (withSplit live.stream live.stream.ring.splitAt) ys ns id later.exited_at
          (readers later) now chargedAt q w load tx

theorem captured {registry id ch offer a}
    (begin : entry.activation.begin registry id ch offer = ok (a, offer))
    {before accepted : entry.pages.Session}
    (validBefore : Pages.Valid before) (p : entry.proto.message.Open) (token : String)
    (lookup : before.id = p.session)
    (offered : entry.opening.offer ⟨token⟩ p before = ok (.Ok offer))
    {old c k orig os} (prior : before.body = .Live old)
    (history : Reachable c k orig os old.stream)
    {test ys ns lost} (atStart : accepted.body = .Live test) (validStart : Pages.Valid accepted)
    (kept : accepted.id = before.id)
    (later : Reconnect.Grows old.stream orig os test.stream ys ns)
    (missing : (StreamProof.history ys ns).bootstrap ((StreamProof.history ys ns).minimumTail c.val k.val)
      (offer.map OpenProof.cursor) = .snapshot lost)
    {s : entry.snapshot_capture.Session} {l} (live : s.observed.body = .Live l)
    (validView : Pages.Valid s.observed) (key : s.observed.id = accepted.id)
    {row : entry.pages.Attachment} (viewer : row ∈ s.observed.attached.val) (viewerId : row.id = id)
    {xs ms} (writes : Reconnect.Grows test.stream ys ns l.stream xs ms)
    {bytes : SnapshotCapture.Bytes} {encodes : V2.SnapshotCapture.Encodes} {screen}
    (image : encodes screen ⟨(Pages.full s.observed).cols, (Pages.full s.observed).rows⟩
      (SnapshotCapture.raw bytes))
    (room : Room bytes.slice 10#usize) (valid : readyEnd (octets bytes.val) ≠ none)
    (frame : 8 < a.max_frame.val)
    (width : bytes.val.length + min a.max_frame.val 65536 ≤ Std.Usize.max) :
    let t := seed a
    ActivationProof.observe id t = a ∧
    (task t).start accepted offer = ok (false, task t) ∧
    entry.snapshot_capture.Task.reset ⟨a.complete, none⟩ = ok ⟨false, none⟩ ∧
    entry.snapshot_capture.request s = ok (some (s.observed.id, s.revision)) ∧
    ∃ (x : SnapshotCapture.Taken) (r : Std.Usize) (n : Std.U64) (packet : entry.opening.Task)
        (u : transfer.Task),
      entry.snapshot_capture.take s bytes = ok x ∧ x.1 = bytes ∧ x.2.2.id = p.session ∧
      id ∈ (readers s.observed).val ∧
      V2.SnapshotCapture.Coherent encodes screen (Pages.full s.observed) (SnapshotCapture.observe x) ∧
      transfer.boundary x.1 = ok (.Ok r) ∧ readyEnd (octets x.1.val) = some r.val ∧
      (task t).send_attached x.2.1 x.2.2 (some n) = ok packet ∧
      packet = sending t x.2.1 x.2.2 (some n) ∧ n.val = (SnapshotCapture.observe x).bytes.length ∧
      (resumed t packet).begin x.1 r none = ok u ∧
      u.channel = ch ∧ u.max_frame = a.max_frame ∧ u.completed = false ∧
      u.snapshot = some (waiting x r) ∧ cut u = (SnapshotCapture.observe x).cursor ∧
      ReadyPrefix u x r ∧ (∃ raw, Served u raw) ∧
      NextPage u x r c k l.stream xs ms id := by
  intro t
  obtain ⟨limit, init, _⟩ := ActivationProof.initial registry id ch offer
  have startup := Prod.mk.inj (ok_injective (begin.symm.trans init)) |>.1
  have paired : ActivationProof.observe id t = a := by subst a; rfl
  have chosen := OpenProof.resumeLater validBefore p token offered atStart validStart prior history later (task t)
  dsimp only at chosen
  rw [missing] at chosen
  have testReach := (Reconnect.growth history (Reconnect.endReady history) later).1
  have reach := (Reconnect.growth testReach (Reconnect.endReady testReach) writes).1
  obtain ⟨request, x, take, obs, _⟩ := SnapshotCapture.live live validView reach bytes
  have cutView : V2.SnapshotCapture.Coherent encodes screen (Pages.full s.observed) (SnapshotCapture.observe x) :=
    obs.symm ▸ V2.SnapshotCapture.coherent image
  have sameKey : x.2.2.id = p.session :=
    (congrArg V2.Session.id cutView.metadata).trans (key.trans (kept.trans lookup))
  have data : x.1 = bytes := by
    unfold entry.snapshot_capture.take at take
    repeat obtain ⟨_, _, take⟩ := success.mp take
    cases ok_injective take
    rfl
  rw [← data] at width room valid
  have space : t.writer.val.length + x.1.val.length + 3 ≤ Std.Usize.max := by
    change 0 + x.1.val.length + 3 ≤ Std.Usize.max
    omega
  have positive : 0 < t.max_frame.val := by change 0 < a.max_frame.val; omega
  obtain ⟨j, n, packet, u, scan, _, sent, same, size, _, started, done, clear, initState, served, _⟩ :=
    handoff t ⟨false, none⟩ x none cutView room valid positive width space
  have seedReset : capturedState t ⟨false, none⟩ = t := rfl
  rw [seedReset] at sent same started initState
  subst packet
  obtain ⟨w, pieces, rfl, written, count, legal⟩ := initState
  have total : n.val = x.1.val.length := by simpa [SnapshotCapture.observe, SnapshotCapture.raw] using size
  rw [total] at legal
  have boundary : j.val ≤ x.1.val.length := by
    simpa [V2.SnapshotCapture.Cut.image, SnapshotCapture.observe, SnapshotCapture.raw] using (scanBounds legal.1).2
  have activeSafe : w.val.length + 2 ≤ Std.Usize.max := by
    change w.val.length ≤ t.writer.val.length + j.val + 1 at count
    omega
  have channel : t.channel = ch := by subst a; rfl
  have listed : id ∈ (readers s.observed).val := by
    simp [readers]; exact ⟨row, viewer, viewerId⟩
  refine ⟨paired, chosen, SnapshotCapture.reset _, request, x, j, n, _, _, take, data, sameKey,
    listed, cutView, scan, legal.1, sent, rfl, size,
    started, channel, rfl, done, rfl, rfl, ⟨pieces, written, legal⟩, served, ?_⟩
  intro later next ys ns _ _ growth fit kept bound available now chargedAt q writer _ low load tx
  apply retained reach x j _ rfl _ clear rfl _ frame growth fit kept bound available id _ _ now
    chargedAt q writer low load tx
  · change (SnapshotCapture.observe x).cursor = _
    rw [cutView.position]
    change Pages.coords s.observed.body = _
    rw [live, Pages.history reach]
  · intro p hp
    have same : waiting x j = p := Option.some.inj hp
    subst p
    exact ⟨boundary, by change j.val + min a.max_frame.val 65536 ≤ _; omega, activeSafe⟩

end WriterServeProof

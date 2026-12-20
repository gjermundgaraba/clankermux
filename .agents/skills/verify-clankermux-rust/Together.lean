import Preflight
import Publish

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer SnapshotTransferProof V2.Activation
open StreamProof (cursor)
namespace WriterServeProof

def AfterPull (w : writer.Writer) (u next : transfer.Task) (load tx : Bool)
    (events : List V2.StreamEvent) : Prop :=
  if events.isEmpty then
    after w u .Idle load tx = ok (.History, next)
  else
    after w u .Sent load tx = ok ((if V2.Writer.closed load tx then .Stop .Disconnected else .Sent), u) ∧
    (V2.Writer.closed load tx = false → u.priority = ok true →
      ∀ later : writer.Writer, later.over_high_water = ok false →
        before later u (.Err .Empty) = ok (.History, next))

theorem follow (w : writer.Writer) (u next : transfer.Task) (load tx : Bool)
    (events : List V2.StreamEvent) (chunk : u.send_snapshot_chunk = ok (true, next)) :
    AfterPull w u next load tx events := by
  unfold AfterPull
  split
  · simp [after, WriterProof.closed, transfer.Task.after_pull, chunk]
  · constructor
    · simp [after, WriterProof.closed, transfer.Task.after_pull]
      split <;> rfl
    · intro _ due later free
      have paused := ok_injective ((WriterProof.pause later).symm.trans free)
      rw [priority] at due
      have credit : (pending u).any (fun p => Server.historyDue p.liveBytes) = true := by
        simpa [pending, Option.any_map] using ok_injective due
      simp [gate, V2.Serve.beforePull, closing, paused, credit, perform, chunk]

def Serviced (t : transfer.Task) (p : transfer.PendingSnapshot)
    (stream : entry.stream.Stream) (xs : List Std.U8) (ms : List Recorded)
    (id : Std.U64) (stamp : Option String) (viewers : alloc.vec.Vec Std.U64)
    (now chargedAt : Nat) (q : input.Session) (w : writer.Writer) (load tx : Bool) : Prop :=
  let h := StreamProof.history xs ms
  ∃ (y : BatchState) (events : List V2.StreamEvent) (a : entry.activation.Task)
      (charged : transfer.Task) (k : Std.Usize) (writer : transfer.Writer) (log : alloc.vec.Vec entry.activation.Effect),
    let u := ActivationProof.carry charged a
    let next := {u with writer, snapshot := sent p k}
    let final := done (ActivationProof.status stamp) h.markers.length (cursor y.task.cursor)
    openTurn w t (.Err .Empty) stream now q = ok (.Poll, t) ∧
    (pulling t).fresh stream = ok ((y.frames, y.budget), y.task) ∧
    h.Serves t.max_frame.val 65536 (cut t) events (cursor y.task.cursor) ∧
    (ActivationProof.post (ActivationProof.observe id t) y.task).after
      ⟨stamp, .Live ⟨stream⟩, viewers⟩ y.frames = ok (ActivationProof.result events.length, a) ∧
    a.log.val.map (ActivationProof.action t.channel) = (events.map Action.send).map some ∧
    t.charge y.budget chargedAt = ok charged ∧ cut u = cursor y.task.cursor ∧ u.completed = final ∧
    u.priority = ok (Server.historyDue (p.live_bytes.val + (events.flatMap V2.StreamEvent.payload).length)) ∧
    AfterPull w u next load tx events ∧
    k.val = min p.bytes.val.length (p.sent.val + min t.max_frame.val 65536) ∧
    ActivationProof.ChunkAttempt t p k writer ∧
    (ActivationProof.observe id u).commit_chunk k p.bytes.len = ok {ActivationProof.observe id next with log} ∧
    log.val = (if final && k.val == p.bytes.val.length then [.Store true .Release] else [])

theorem turn {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (split : Nat) (t : transfer.Task)
    (start : (StreamProof.history xs ms).Genuine (cut t))
    (now : Nat) (q : input.Session) (admitted : request xs ms c l t now q = none)
    (w : writer.Writer) (eligibleTurn : eligible w t)
    (frame : 8 < t.max_frame.val)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) 65536 < Std.Usize.max)
    (id : Std.U64) (stamp : Option String) (viewers : alloc.vec.Vec Std.U64)
    (p : transfer.PendingSnapshot) (active : t.snapshot = some p) (safe : RoomForHistory t)
    (chargedAt : Nat) (load tx : Bool) :
    Serviced t p (withSplit s split) xs ms id stamp viewers now chargedAt q w load tx := by
  obtain ⟨_, y, _, poll, fresh, bounds, input, run, _⟩ :=
    awake r fits split t start now q admitted w eligibleTurn frame room space
  obtain ⟨valid, width, capacity⟩ := safe p active
  obtain ⟨events, a, charged, k, writer, log, served, stage, sends, paid, position,
    bit, priority, chunk, count, bytes, commit, released⟩ :=
    ActivationProof.deferred r fits bounds start input rfl run rfl stamp viewers id t p chargedAt
      active (allowed eligibleTurn).2 rfl rfl rfl valid width capacity
  exact ⟨y, events, a, charged, k, writer, log, poll, fresh, served, stage, sends, paid, position,
    bit, priority, follow w _ _ load tx events chunk, count, bytes, commit, released⟩

end WriterServeProof

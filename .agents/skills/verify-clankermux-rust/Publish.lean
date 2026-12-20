import ActivationProof
import SnapshotTransferProof

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer SnapshotTransferProof
open entry.activation
namespace ActivationProof

def observe (id : Std.U64) (t : transfer.Task) : Task :=
  ⟨id, t.channel, t.finished, false, t.max_frame, ⟨t.cursor.offset, t.cursor.marker⟩,
    t.snapshot.map (fun _ => ()), t.last_output.map (fun _ => ()), t.completed, alloc.vec.Vec.new _⟩

theorem publish (id : Std.U64) (t : transfer.Task) (p : transfer.PendingSnapshot)
    (active : t.snapshot = some p) (valid : p.sent.val ≤ p.bytes.val.length)
    (fits : p.sent.val + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (space : t.writer.val.length + 2 ≤ Std.Usize.max) :
    ∃ (n : Std.Usize) (payload : Slice Std.U8) (w : transfer.Writer) (log : alloc.vec.Vec Effect),
      let next := {t with writer := w, snapshot := sent p n}
      t.send_snapshot_chunk = ok (true, next) ∧
      n.val = min p.bytes.val.length (p.sent.val + min t.max_frame.val 65536) ∧
      payload.val = (p.bytes.val.drop p.sent.val).take (n.val - p.sent.val) ∧
      (observe id t).commit_chunk n p.bytes.len = ok {observe id next with log} ∧
      log.val = (if t.completed && n.val == p.bytes.val.length then [.Store true .Release] else []) ∧
      w.val = t.writer.val ++ emitted t.channel payload (n.val = p.bytes.val.length) := by
  obtain ⟨n, payload, w, call, count, data, trace⟩ :=
    SnapshotTransferProof.chunk t p active valid fits space
  have pending : (observe id t).snapshot = some () := by simp [observe, active]
  obtain ⟨log, commit, value⟩ := chunk (observe id t) n p.bytes.len pending
    (by simp [observe]; scalar_tac)
  refine ⟨n, payload, w, log, call, count, data, ?_, ?_, trace⟩
  · rw [commit]
    by_cases last : n.val = p.bytes.val.length <;> simp [observe, active, sent, last]
  · rw [value]
    by_cases last : n.val = p.bytes.val.length <;>
      simp [observe, active, notice, V2.Activation.note, last]

open StreamProof V2.Activation

def carry (t : transfer.Task) (a : Task) : transfer.Task :=
  {t with cursor := ⟨a.cursor.offset, a.cursor.marker⟩, completed := a.complete}

def ChunkAttempt (t : transfer.Task) (p : transfer.PendingSnapshot)
    (k : Std.Usize) (w : transfer.Writer) : Prop :=
  ∃ bytes : Slice Std.U8,
    bytes.val = (p.bytes.val.drop p.sent.val).take (k.val - p.sent.val) ∧
    w.val = t.writer.val ++ emitted t.channel bytes (k.val = p.bytes.val.length)

theorem deferred {s c l xs ms split x y n} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (bounds : Finality.Bounds c l xs ms x)
    (start : (history xs ms).Genuine (cursor x.task.cursor))
    (input : frameInput (withSplit s split) x.task.cursor.marker = ok x.pending)
    (fresh : x.frames.val = []) (run : BatchRun (withSplit s split) x y n)
    (full : x.budget.val = 65536)
    (stamp : Option String) (viewers : alloc.vec.Vec Std.U64) (id : Std.U64)
    (t : transfer.Task) (p : transfer.PendingSnapshot) (now : Nat)
    (active : t.snapshot = some p) (allowed : t.priority = ok false)
    (channel : t.channel = x.task.channel) (width : t.max_frame = x.task.max_frame)
    (cutAt : cut t = cursor x.task.cursor)
    (valid : p.sent.val ≤ p.bytes.val.length)
    (chunkFits : p.sent.val + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (room : t.writer.val.length + 2 ≤ Std.Usize.max) :
    let h := history xs ms
    let stage := post (observe id t) y.task
    let final := done (status stamp) h.markers.length (cursor y.task.cursor)
    ∃ (events : List V2.StreamEvent) (a : Task) (charged : transfer.Task) (k : Std.Usize)
        (w : transfer.Writer) (log : alloc.vec.Vec Effect),
      let u := carry charged a
      let next := {u with writer := w, snapshot := sent p k}
      h.Serves t.max_frame.val 65536 (cut t) events (cursor y.task.cursor) ∧
      stage.after ⟨stamp, .Live ⟨withSplit s split⟩, viewers⟩ y.frames = ok (result events.length, a) ∧
      a.log.val.map (action t.channel) = (events.map Action.send).map some ∧
      t.charge y.budget now = ok charged ∧ cut u = cursor y.task.cursor ∧ u.completed = final ∧
      u.priority = ok (Server.historyDue (p.live_bytes.val + (events.flatMap V2.StreamEvent.payload).length)) ∧
      u.send_snapshot_chunk = ok (true, next) ∧
      k.val = min p.bytes.val.length (p.sent.val + min t.max_frame.val 65536) ∧
      ChunkAttempt t p k w ∧
      (observe id u).commit_chunk k p.bytes.len = ok {observe id next with log} ∧
      log.val = (if final && k.val == p.bytes.val.length then [.Store true .Release] else []) := by
  intro h stage final
  obtain ⟨events, out, servedHistory, paired, actual, sentFrames⟩ :=
    served r fits bounds start input fresh run stamp viewers (observe id t)
  obtain ⟨es, charged, pairs, _, credit, chargeCall, priority, _⟩ :=
    liveBatch r fits bounds start input run full t p now active allowed channel width cutAt
  rw [channel, fresh, List.length_nil, List.drop_zero] at pairs
  have eq : events = es := List.map_injective_iff.mpr (Option.some_injective _) (paired.symm.trans pairs)
  subst es
  have cap : p.live_bytes.val < 65536 := by
    simpa [SnapshotTransferProof.priority, active, Server.historyDue] using allowed
  obtain ⟨b, applied, amount⟩ := charge t p y.budget now active (by omega) (by scalar_tac)
  have changed := ok_injective (chargeCall.symm.trans applied)
  subst charged
  let task := {stage with complete := final, log := out}
  let u := carry {t with snapshot := some {p with live_bytes := b}, last_output := timestamp t y.budget now} task
  obtain ⟨k, bytes, w, log, sentChunk, offset, data, commit, value, trace⟩ :=
    publish id u {p with live_bytes := b} rfl valid chunkFits room
  refine ⟨events, task, _, k, w, log, ?_, actual, ?_, applied, rfl, rfl, ?_, ?_, offset, ⟨bytes, data, trace⟩, ?_, value⟩
  · rw [width, cutAt, ← full]; exact servedHistory
  · rw [channel]
    simpa [post, observe, active, afterPull, note] using sentFrames
  · simpa [carry, transfer.Task.priority] using priority
  · have same : sent {p with live_bytes := b} k = sent p k := by simp [sent]
    rw [same] at sentChunk
    exact sentChunk
  · have same : sent {p with live_bytes := b} k = sent p k := by simp [sent]
    rw [same] at commit
    exact commit

end ActivationProof

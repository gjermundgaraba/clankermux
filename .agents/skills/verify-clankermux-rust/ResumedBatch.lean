import BatchWire
import Backedge
import V2.Replay

open Aeneas Aeneas.Std Result
open StreamProof V2.Client
namespace ResumedBatch

structure Sent (s : entry.stream.Stream) (t z : entry.Task) (h : V2.History)
    (fs : alloc.vec.Vec entry.Trace) (events : List V2.StreamEvent) : Prop where
  call : ∃ b, t.fresh s = ok ((fs, b), z)
  wire : List.Forall₂ (BatchWire.Linked t.channel t.max_frame.val) fs.val events
  serves : h.Serves t.max_frame.val 65536 (cursor t.cursor) events (cursor z.cursor)
  ready : Playable false (attempts events) events

theorem send {s c k xs ms} (source : Reachable c k xs ms s)
    (legal : Finality.Legal xs ms) (fits : UScalar.inBounds .U64 xs.length)
    (split : Nat) (t : entry.Task)
    (aligned : (history xs ms).Genuine (cursor t.cursor))
    (kept : (cursor t.cursor).covers ((history xs ms).minimumTail c.val k.val))
    (width : 8 < t.max_frame.val) (cap : t.max_frame.val ≤ 1048576)
    (room : UScalar.inBounds .U64 (t.cursor.offset.val + 65536))
    (space : ms.length - t.cursor.marker.val +
      min (xs.length - t.cursor.offset.val) 65536 < Std.Usize.max) :
    ∃ z fs events, Sent (withSplit s split) t z (history xs ms) fs events := by
  have ready := BatchWire.ready (atCursor := t.cursor) aligned kept
  obtain ⟨_, yes, _, resume, _, test, _⟩ := Reconnect.decisions source fits split t ready.valid
  cases test.mpr ⟨⟨ready.lo, ready.kept⟩, ready.hi⟩
  obtain ⟨_, y, _, events, bounds, input, run, _, _, projected, served⟩ :=
    enabled source fits split t aligned resume width 65536#usize room space
  refine ⟨y.task, y.frames, events, ⟨⟨_, Backedge.fresh input run⟩,
    BatchWire.outputs _ projected served.tracked cap, served, ?_⟩⟩
  obtain ⟨seen, paired, _, valid⟩ :=
    StreamProof.replay source legal aligned (.pull .first fits bounds input run)
  have equal : events = seen := by
    apply List.map_injective_iff.mpr (Option.some_injective _)
    simpa [alloc.vec.Vec.new, projected] using paired
  rw [equal]
  exact (playable false seen).mpr valid

theorem pending {s c k xs ms} (source : Reachable c k xs ms s)
    {t z split traces events}
    (batch : Sent (withSplit s split) t z (history xs ms) traces events)
    (due : cursor t.cursor ≠ (history xs ms).cursor) :
    events ≠ [] ∧ traces.val ≠ [] := by
  have different : events ≠ [] := by
    intro empty
    have same := batch.serves.tracked
    rw [empty, V2.track, Option.some.injEq] at same
    have progress := batch.serves.progress
    rw [← same] at progress
    have enough : (history xs ms).bytes.length - (cursor t.cursor).offset ≤ 65536 := by omega
    have bounded : ∀ m ∈ (history xs ms).markers, m.offset ≤ (history xs ms).bytes.length := by
      simp only [history, List.forall_mem_map, marker, List.length_map]
      exact (recordedOrder source).2
    exact due (same.trans (batch.serves.all bounded enough).1)
  refine ⟨different, ?_⟩
  intro empty
  have wire := batch.wire
  rw [empty] at wire
  cases wire
  exact different rfl

end ResumedBatch

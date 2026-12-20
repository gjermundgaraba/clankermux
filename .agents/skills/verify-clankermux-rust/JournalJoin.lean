import TrafficProof
import Subscription
open Aeneas Aeneas.Std Result V2.Writer
namespace WriterProof

theorem replayRefusal {l xs d s} (h : Journal.Valid l xs d s) (w : entry.journal.Writer)
    (after : Std.U64) {a b : Frame} {more : List Frame}
    (due : xs.drop (max d after.val) = a :: b :: more)
    (m : Std.Usize) (configured : l.max_frame.val = m.val)
    (bound : highWater + 4 * m.val ≤ Std.Usize.max)
    (grant : w.remaining.items.length = 1) :
    let one : Delta (entry.journal.Call × List UInt8) := ⟨w.id.val, (.Send a, bytes a), true⟩
    let two : Delta (entry.journal.Call × List UInt8) := ⟨w.id.val, (.Send b, bytes b), false⟩
    ∃ u t r q,
      entry.journal.replay_events s after w = ok (false, u) ∧
      u.trace.items = w.trace.items ++ [one.value.1, two.value.1] ∧
      writer.Writer.send ⟨m, 0#usize⟩ a false (.Ok ()) blank = ok (one.accepted, t) ∧
      writer.Writer.send ⟨m, a.len⟩ b false (.Err ()) blank = ok (two.accepted, r) ∧
      r.attempt = some ⟨b, false⟩ ∧
      Traffic w.id.val l.max_frame.val Prod.snd .initial [one, two] q ∧
      q.pending = [item ⟨a, false⟩] ∧ q.receiverClosed = true ∧
      q.queued = a.val.length + b.val.length ∧ q.refused = b.val.length := by
  intro one two
  have room := ((h.minimal.2 (max d after.val)).mpr (le_max_left _ _)).2
  rw [due, configured] at room
  simp only [Journal.total, List.map_cons, List.sum_cons] at room
  have replay := Journal.replayCalls h after w
  dsimp only at replay
  rw [due, show Journal.complete w (a :: b :: more) = false by simp [Journal.complete, grant]] at replay
  let zero : writer.Writer := ⟨m, 0#usize⟩
  let prior : writer.Writer := ⟨m, a.len⟩
  have first : send m.val 0 false true (bytes a) =
      ⟨some (item ⟨a, false⟩), true, a.val.length, false, false⟩ := by
    simp [send, bytes, item, overLimit]; omega
  have initial : Traffic w.id.val zero.max_frame.val
      (@Prod.snd entry.journal.Call (List UInt8)) .initial [] .initial := .empty
  obtain ⟨accepted, t, sent, result, step⟩ := encoded zero (.Send a) a (.Ok ()) initial rfl rfl
    (by change 0 + a.val.length ≤ _; omega) bound
  obtain rfl : accepted = true := congrArg Offer.accepted result
  rw [result, show Queue.initial.queued = 0 from rfl, show Queue.initial.closing = false from rfl,
    show core.result.Result.ok? (.Ok () : Outcome) = true from rfl, first] at step
  have sumRoom : a.val.length + b.val.length ≤ Std.Usize.max := by omega
  obtain ⟨rejected, r, tried, outcome, _, _, attempted⟩ := offer prior b false (.Err ())
    sumRoom bound
  obtain rfl : rejected = false := congrArg Offer.accepted outcome
  have finish := resolved prior b (.Err ()) step rfl rfl
    sumRoom bound two rfl rfl tried
  rw [configured]
  refine ⟨_, _, _, _, replay, ?_, sent, tried, attempted, finish, ?_⟩
  · simp [Journal.attempts, grant, one, two]
  · erw [outcome]
    simp [Queue.offer, Queue.initial, send, bytes, core.result.Result.ok?, prior, alloc.vec.Vec.len]

end WriterProof

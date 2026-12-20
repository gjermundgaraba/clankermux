import V2.Traffic
import WriterProof

open Aeneas Aeneas.Std Result V2.Writer
namespace WriterProof

variable {α : Type} {key : Nat} {encode : α → List UInt8} {start q : Queue} {ds : List (Delta α)}

theorem record (w : writer.Writer) (value : α) (f : Frame) (rx : Outcome)
    (prior : Traffic key w.max_frame.val encode start ds q) (allowed : q.allowsTx (core.result.Result.ok? rx))
    (count : w.queued.val = q.queued) (chosen : bytes f = encode value)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
      let d : Delta α := ⟨key, value, accepted⟩
      let result := observed w.queued.val q.closing accepted t
      result = send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (encode value) ∧
      Traffic key w.max_frame.val encode start (ds ++ [d]) (q.offer result) := by
  obtain ⟨accepted, t, call, obs, _⟩ := offer w f q.closing rx room limit
  rw [chosen, count] at obs
  refine ⟨accepted, t, call, ?_⟩
  simp only [count]
  refine ⟨obs, ?_⟩
  have result : accepted =
      (send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (encode value)).accepted :=
    congrArg Offer.accepted obs
  rw [obs, result]
  exact prior.sendHere value _ allowed

theorem encoded (w : writer.Writer) (call : α) (f : Frame) (rx : Outcome)
    {calls : List (Delta (α × List UInt8))}
    (prior : Traffic key w.max_frame.val Prod.snd start calls q) (allowed : q.allowsTx (core.result.Result.ok? rx))
    (count : w.queued.val = q.queued)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
      let delta : Delta (α × List UInt8) := ⟨key, (call, bytes f), accepted⟩
      let result := observed w.queued.val q.closing accepted t
      result = send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (bytes f) ∧
      Traffic key w.max_frame.val Prod.snd start (calls ++ [delta]) (q.offer result) :=
  record w (call, bytes f) f rx prior allowed count rfl room limit

theorem resolved (w : writer.Writer) (f : Frame) (rx : Outcome)
    (prior : Traffic key w.max_frame.val encode start ds q) (allowed : q.allowsTx (core.result.Result.ok? rx))
    (count : w.queued.val = q.queued)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max)
    (d : Delta α) (same : d.writer = key) (chosen : bytes f = encode d.value)
    {t} (call : w.send f q.closing rx blank = ok (d.accepted, t)) :
    Traffic key w.max_frame.val encode start (ds ++ [d])
      (q.offer (observed w.queued.val q.closing d.accepted t)) := by
  obtain ⟨r, u, actual, _, step⟩ :=
    record w d.value f rx prior allowed count chosen room limit
  have eq := Prod.mk.inj (ok_injective (actual.symm.trans call))
  subst key
  rw [eq.1, eq.2] at step
  exact step

theorem interleave (w : writer.Writer) (f : Frame) (rx : Outcome)
    (prior : Traffic key w.max_frame.val encode start ds q) (allowed : q.allowsTx (core.result.Result.ok? rx))
    (count : w.queued.val = q.queued) (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
      Traffic key w.max_frame.val encode start ds (q.offer (observed w.queued.val q.closing accepted t)) := by
  obtain ⟨accepted, t, call, obs, _⟩ := offer w f q.closing rx room limit
  refine ⟨_, _, call, ?_⟩
  rw [obs, count]
  exact prior.producer _ _ allowed

theorem interleaveLast (w : writer.Writer) (f : Frame) (rx : Outcome)
    (prior : Traffic key w.max_frame.val encode start ds q) (allowed : q.allowsTx (core.result.Result.ok? rx))
    (count : w.queued.val = q.queued) :
    ∃ t, w.send_last f q.closing rx blank = ok t ∧
      Traffic key w.max_frame.val encode start ds (q.offer (observed w.queued.val q.closing
        (t.attempt.isSome && core.result.Result.ok? rx) t)) := by
  obtain ⟨t, call, _, _, obs⟩ := last w f q.closing rx
  refine ⟨_, call, ?_⟩
  rw [obs, count]
  exact prior.last _ _ allowed

theorem drainHead {m xs} (before : Std.Usize) (x : writer.Outgoing) (result : Outcome)
    (prior : Traffic key m encode start ds q) (valid : Run m start)
    (live : q.progress = .more) (count : before.val = q.queued) (head : q.pending = item x :: xs) :
    ∃ t, writer.write_queued before (some x) result blankDrain = ok t ∧
      effects before.val (some x.frame) t (drain before.val (item x) (core.result.Result.ok? result)) ∧
      Traffic key m encode start ds (q.write (item x) (core.result.Result.ok? result)) := by
  obtain ⟨t, write, outcome, _⟩ := service before x result (prior.run valid) live count head
  exact ⟨_, write, outcome, prior.write live head _⟩

end WriterProof

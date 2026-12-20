import TrafficProof

open Aeneas Aeneas.Std Result V2.Writer
namespace WriterProof

theorem overflowAccepted (w : writer.Writer) (f : Frame)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max)
    (high : highWater + 4 * w.max_frame.val < w.queued.val + f.val.length) :
    ∃ t, w.send f false (.Ok ()) blank = ok (true, t) ∧
      t.attempt = some ⟨f, false⟩ ∧ t.debit = some f.len ∧ t.close = some true ∧ t.notify = true ∧
      w.send f true (.Ok ()) blank = ok (false, blank) := by
  obtain ⟨a, t, call, result, debit, close, attempted⟩ := offer w f false (.Ok ()) room limit
  have trigger := (trip w.max_frame.val w.queued.val true (bytes f) (by simpa [bytes] using high)).1
  have eq := result.trans trigger
  have signal : t.notify = true := congrArg Offer.overflow eq
  have ok : a = true := congrArg Offer.accepted eq
  subst a
  exact ⟨_, call, attempted, debit, by rw [close, signal]; rfl, signal, rfl⟩

theorem repeated {α : Type} (key : Nat) (call : α) (f : Frame)
    (small : f.val.length ≤ 1024) :
    let d : Delta (α × List UInt8) := ⟨key, (call, bytes f), true⟩
    let refused := { d with accepted := false }
    let x := item ⟨f, false⟩
    ∃ q a b c drain,
      writer.Writer.send ⟨1024#usize, 0#usize⟩ f false (.Ok ()) blank = ok (true, a) ∧
      writer.write_queued f.len (some ⟨f, false⟩) (.Ok ()) blankDrain = ok drain ∧
      drain.frame = some f ∧
      writer.Writer.send ⟨1024#usize, 0#usize⟩ f false (.Ok ()) blank = ok (true, b) ∧
      writer.Writer.send ⟨1024#usize, f.len⟩ f false (.Err ()) blank = ok (false, c) ∧
      c.attempt = some ⟨f, false⟩ ∧
      Traffic key 1024 Prod.snd .initial [d, d, refused] q ∧
      q.accepted = [x, x] ∧ q.written = [x] ∧ q.pending = [x] ∧ q.refused = f.val.length ∧
      q.closing = false ∧ q.progress = .more ∧ q.receiverClosed = true := by
  intro d refused x
  let zero : writer.Writer := ⟨1024#usize, 0#usize⟩
  let one : writer.Writer := ⟨1024#usize, f.len⟩
  have bound : highWater + 4 * zero.max_frame.val ≤ Std.Usize.max := by
    unfold highWater zero; scalar_tac
  have less : overLimit zero.max_frame.val f.val.length = false := by
    simp [overLimit, highWater, zero]; omega
  have first : send zero.max_frame.val 0 false true (bytes f) =
      ⟨some x, true, f.val.length, false, false⟩ := by simp [send, bytes, less, x, item]
  let step : Traffic key zero.max_frame.val (@Prod.snd α (List UInt8)) .initial [] .initial := .empty
  obtain ⟨a, u, run, result, after⟩ := encoded zero call f (.Ok ()) step rfl rfl
    (by unfold zero; scalar_tac) bound
  have ok : a = true := congrArg Offer.accepted result
  subst a
  rw [result, show Queue.initial.queued = 0 from rfl, show Queue.initial.closing = false from rfl,
    show core.result.Result.ok? (.Ok () : Outcome) = true from rfl, first] at after
  obtain ⟨drained, write, facts, again⟩ := drainHead f.len ⟨f, false⟩ (.Ok ()) after .start
    rfl rfl (xs := []) rfl
  have reset : (Queue.initial.offer ⟨some x, true, f.val.length, false, false⟩).write x true =
      {Queue.initial with accepted := [x], written := [x]} := by
    simp [Queue.write, Queue.offer, Queue.initial, drain, item, bytes, x]
  rw [show core.result.Result.ok? (.Ok () : Outcome) = true from rfl, reset] at again
  obtain ⟨b, v, sent, result2, second⟩ := encoded zero call f (.Ok ()) again rfl rfl
    (by unfold zero; scalar_tac) bound
  have yes : b = true := congrArg Offer.accepted result2
  subst b
  rw [result2] at second
  change Traffic key zero.max_frame.val Prod.snd _ [d, d] (_root_.V2.Writer.Queue.offer
    _ (send zero.max_frame.val 0 false true (bytes f))) at second
  rw [first] at second
  obtain ⟨c, t, failed, obs, _, _, attempted⟩ := offer one f false (.Err ())
    (by unfold one; scalar_tac) bound
  have no : c = false := congrArg Offer.accepted obs
  subst c
  have final := resolved one f (.Err ()) second rfl rfl (by unfold one; scalar_tac) bound refused
    rfl rfl failed
  refine ⟨_, u, v, t, drained, run, write, facts.1, sent, failed, attempted, final, ?_⟩
  erw [obs]
  simp [Queue.offer, Queue.initial, send, core.result.Result.ok?, bytes, one, alloc.vec.Vec.len, overLimit, highWater]; omega

end WriterProof

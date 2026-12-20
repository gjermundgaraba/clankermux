import TrafficExample
import WriterServeProof

open Aeneas Aeneas.Std Result V2.Writer
namespace WriterServeProof

theorem refused {α : Type} {key encode start ds q}
    (w : writer.Writer) (t : transfer.Task)
    (steps : Traffic key w.max_frame.val encode start ds q)
    (d : Delta α) (seen : d ∈ ds) (rejected : Refused key d) :
    w.is_closed q.closing q.receiverClosed = ok true ∧
    after w t .Sent q.closing q.receiverClosed = ok (.Stop .Disconnected, t) := by
  have blocked := steps.noReopen.2 d seen rejected
  have check : w.is_closed q.closing q.receiverClosed = ok true := by
    rw [WriterProof.closed]; exact congrArg ok blocked
  exact ⟨check, by simp [after, check, transfer.Task.after_pull]⟩

theorem exhausted {α : Type} {key m encode start q} {ds : List (Delta α)}
    (steps : Traffic key m encode start ds q) (live : q.progress = .more) (empty : q.pending = [])
    (n : Std.Usize) (count : n.val = q.queued) (result : WriterProof.Outcome) :
    ∃ d, writer.write_queued n none result WriterProof.blankDrain = ok d ∧
      WriterProof.effects n.val none d (V2.Writer.exhausted q.queued) ∧
      q.finishRx.progress = .finish ∧ q.finishRx.receiverClosed = true ∧
      Traffic key m encode start ds q.finishRx := by
  obtain ⟨d, call, seen⟩ := WriterProof.exhausted n result
  exact ⟨d, call, by rw [← count]; exact seen, rfl, rfl, steps.finishRx live empty⟩

theorem closedDrain (key : Nat) (f : WriterProof.Frame) (small : f.val.length ≤ 1024)
    (t : transfer.Task) :
    let w : writer.Writer := ⟨1024#usize, UScalar.ofNatCore (f.val.length + f.val.length) (by scalar_tac)⟩
    let x := WriterProof.item ⟨f, false⟩
    let value := ((), WriterProof.bytes f)
    let delta : Delta (Unit × List UInt8) := ⟨key, value, true⟩
    let calls := [delta, delta, {delta with accepted := false}]
    ∃ q d, Traffic key 1024 Prod.snd .initial calls q ∧ q.pending = [x] ∧
      q.progress = .more ∧ q.closing = false ∧ q.receiverClosed = true ∧
      w.queued.val = q.queued ∧ after w t .Sent q.closing q.receiverClosed = ok (.Stop .Disconnected, t) ∧
      writer.write_queued w.queued (some ⟨f, false⟩) (.Ok ()) WriterProof.blankDrain = ok d ∧
      d.frame = some f ∧
      Traffic key 1024 Prod.snd .initial calls (q.write x true) ∧
      (q.write x true).written = [x, x] ∧ (q.write x true).queued = f.val.length ∧
      (q.write x true).receiverClosed = true := by
  intro w x value delta calls
  obtain ⟨q, _, _, _, _, _, _, _, _, _, _, steps, _, written, pending, unreturned, no⟩ :=
    WriterProof.repeated key () f small
  have counted := (steps.run .start).conservation.2
  simp only [pending, unreturned, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at counted
  have total : q.queued = f.val.length + f.val.length := by
    simpa [charge, WriterProof.item, WriterProof.bytes] using counted
  have nval : w.queued.val = q.queued := by rw [total]; exact UScalar.ofNatCore_val_eq _
  obtain ⟨d, send, seen, next⟩ := WriterProof.drainHead w.queued ⟨f, false⟩ (.Ok ()) steps .start
    no.2.1 nval pending
  have fail := refused w t steps {delta with accepted := false} (by simp [delta, value]) ⟨rfl, rfl⟩
  refine ⟨q, d, steps, pending, no.2.1, no.1, no.2.2, nval, fail.2, send, seen.1, next, ?_⟩
  simp [Queue.write, written, no.2.2, total, drain, x, WriterProof.item, WriterProof.bytes]

end WriterServeProof

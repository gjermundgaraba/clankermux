import DispatchReach
open Aeneas Aeneas.Std Result
open V2.Dispatch V2.Writer

namespace Operation
variable {T : Type}

theorem completion (pending : gate.PendingMap) (claim : gate.Claim) (out : Delivery T) :
    if (Ticket.state pending).active claim.id.val = some claim.serial.val then
      ∃ next, gate.finished pending claim out = ok (some (claim.id, out), next) ∧
        Ticket.state next = V2.Pending.remove (Ticket.state pending) claim.id.val
    else gate.finished pending claim out = ok (none, pending) :=
  Ticket.resolve pending claim out

theorem later (pending : gate.PendingMap) (claim : gate.Claim) (out : Delivery T)
    (w : writer.Writer) (rx : WriterProof.Outcome) (encode : T → V2.Json) (frames : Frames)
    {key : Nat} {start q : Queue} {calls : List (Delta TrafficItem)}
    (prior : Traffic key w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (capacity : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    let r := report .completion out
    if (Ticket.state pending).active claim.id.val = some claim.serial.val then
      ∃ next, gate.finished pending claim out = ok (some (claim.id, out), next) ∧
        Ticket.state next = V2.Pending.remove (Ticket.state pending) claim.id.val ∧
        (Encodings frames w.max_frame.val encode claim.id.val r →
          w.queued.val + (frames.final w.max_frame.val encode claim.id.val r).val.length ≤ Std.Usize.max →
          Sent (key := key) (start := start) (q := q) (calls := calls) w rx claim.id .completion out encode frames)
    else gate.finished pending claim out = ok (none, pending) := by
  have actual := completion pending claim out
  intro result
  split at actual
  · next active =>
    rw [ite_eq_left active]
    obtain ⟨next, ran, after⟩ := actual
    exact ⟨next, ran, after, fun supplied room =>
      offered w rx _ _ _ encode frames supplied prior allowed count room capacity⟩
  · next stale => rw [ite_eq_right stale]; exact actual

end Operation

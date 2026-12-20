import ArmProof
import Pending

open Aeneas Aeneas.Std Result entry entry.plain.decision
open StreamProof (cursor)

namespace Wait

theorem ticket {compile f facts} (valid : represents compile f facts)
    (pos : proto.message.StreamCursor) (now : Nat)
    (p : gate.PendingMap) (id : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max) :
    ∃ w c after, Waiter.new f pos = ok w ∧
      armedLike compile now w (V2.Wait.arm facts (cursor pos) now) ∧
      gate.wait_ticket p id stop stop = ok ((c, stop), after) ∧
      V2.Pending.ticket (Ticket.state p) id.val .wait true =
        some (Ticket.claim c, Ticket.state after) := by
  obtain ⟨w, call, _, spec⟩ := arm valid pos now
  obtain ⟨c, after, registered, _, _, claim, _⟩ := Ticket.launch p true id stop room
  exact ⟨w, c, after, call, spec, registered, claim⟩

theorem sendTicket {compile f facts} (valid : represents compile f facts)
    {s : plain.decision.Session} {pos : proto.message.StreamCursor}
    (current : s.cursor = ok pos) (now : Nat) (timeout : Option core.time.Duration)
    (p : gate.PendingMap) (id caller : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max)
    {Y : Type} (answer : Ticket.Answer Y) :
    ∃ w c after reply found cleared,
      Waiter.for_send f s = ok w ∧
      armedLike compile now w (V2.Wait.forSend facts (cursor pos) s.records.tick.val now) ∧
      Ticket.initiate p id stop (some (w, timeout)) = ok (some (c, stop), after) ∧
      Ticket.state after = (V2.Pending.queued (Ticket.state p) id.val pos (some (w, timeout))).2 ∧
      gate.after_write id pos (some (w, timeout)) (some (c, stop)) (.Ok ()) =
        ok (.Spawn (c, stop) w timeout pos) ∧
      gate.after_write id pos (some (w, timeout)) (some (c, stop)) (.Err ()) =
        ok (.Finish c .Internal) ∧
      gate.cancelling after caller ⟨id⟩ = ok ((caller, reply, found), cleared) ∧
      Ticket.cancelResult caller.val reply found =
        [.reject id.val .cancelled, .cancelled caller.val true] ∧
      gate.finish cleared c (.Err .Internal : Ticket.Answer Unit) = ok (none, cleared) ∧
      gate.finish cleared c answer = ok (none, cleared) := by
  obtain ⟨w, call, _, spec⟩ := forSend valid current now
  obtain ⟨c, after, reply, found, cleared, start, cancel, replies, failure, silent, success, late⟩ :=
    Ticket.acknowledgedAfterCancel p id caller w timeout pos stop room answer
  obtain ⟨token, next, same, state, _⟩ :=
    Ticket.acknowledged p id pos stop (some (w, timeout)) (fun _ => room)
  rw [start, ok.injEq, Prod.mk.injEq] at same
  rw [← same.2] at state
  exact ⟨w, c, after, reply, found, cleared, call, spec, start, state, success, failure,
    cancel, replies, silent, late⟩

end Wait

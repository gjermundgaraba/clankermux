import Pending
import ChannelRows

open Aeneas Aeneas.Std Result gate
open V2.Channels

namespace Slots

theorem reset (a : Access) (r : Registry) :
    ∃ c, Connection.start a r = ok c ∧ c.registry = r ∧ c.access = a ∧
      Rendezvous.stage c = .awaiting ∧ c.subscribed = false ∧ view c = [] ∧
      (∀ ch, c.handle ch = ok none ∧ c.drop_close ch = ok none ∧ c.writable ch = ok .Missing) ∧
      (∀ req : Admission.Request, (∃ scope, a = .Interact scope) → req.method = "send" →
        req.method.toByteArray.size ≤ Std.U32.max →
        Admission.small (Admission.authority a).scope → Admission.small (Admission.sessionField req.params) →
        c.permits req = ok false) := by
  obtain ⟨c, start, stage, role, registry, once, empty⟩ := Rendezvous.initial a r
  refine ⟨c, start, registry, role, stage, once, by simp [view, empty], ?_, ?_⟩
  · intro ch
    simp [Connection.drop_close, Connection.close_target, Connection.writable, Admission.onChannel, empty]
  · rintro req ⟨scope, access⟩ cmd nameLen bound size
    rw [Admission.permits c req nameLen (by rw [role]; exact bound) size, role, access, cmd]
    cases scope <;> cases Admission.sessionField req.params <;>
      simp [V2.Access.permits, Admission.observed, empty, Admission.authority, show V2.Method.parse "send" = some .send from rfl, V2.Method.minAccess]

theorem restart {T : Type} (old : PendingMap) (claim : Claim) (stale reply : Ticket.Answer T)
    (stop : Nat) :
    ∃ cleared blank fresh active next,
      disconnect old = ok cleared ∧ Ticket.state cleared = V2.Pending.disconnect (Ticket.state old) ∧
      gate.fresh = ok blank ∧ Ticket.state blank = V2.Pending.empty ∧
      register blank claim.id stop stop = ok ((fresh, stop), active) ∧
      fresh.id = claim.id ∧ fresh.serial.val = 1 ∧
      finish cleared claim stale = ok (none, cleared) ∧
      finish active fresh reply = ok (some (claim.id, reply), next) ∧
      (Ticket.state next).active claim.id.val = none := by
  obtain ⟨cleared, stopOld, dead, ignored⟩ := Ticket.stopped old claim stale
  obtain ⟨blank, fresh, new⟩ := Ticket.initial
  have size : blank.serial.val = 0 := congrArg V2.Pending.State.serial new
  obtain ⟨c, active, issued, _, registered⟩ := Ticket.register blank claim.id stop
    (by rw [size]; scalar_tac)
  rw [new] at registered
  obtain ⟨identity, entries⟩ := Prod.mk.inj registered
  have same : c.id = claim.id := IScalar.eq_of_val_eq (congrArg V2.Pending.Claim.id identity)
  have one : c.serial.val = 1 := congrArg V2.Pending.Claim.generation identity
  obtain ⟨result, next, endCall, answer, exactResult, _⟩ := Ticket.finish active c reply
  simp [entries, Ticket.claim, same, one, V2.Pending.empty, V2.Pending.finish] at answer
  have sent : result ≠ none := by
    rintro rfl
    cases Ticket.outcome reply <;> simp_all [Ticket.terminal]
  obtain ⟨⟨id, got⟩, okResult⟩ := Option.ne_none_iff_exists'.mp sent
  obtain ⟨idEq, bytes⟩ := exactResult id got okResult
  refine ⟨_, _, _, _, next, stopOld, dead, fresh, new, issued, same, one, ignored, ?_, ?_⟩
  · simpa only [okResult, idEq, same, bytes] using endCall
  · simp [answer.2, V2.Pending.remove]

end Slots

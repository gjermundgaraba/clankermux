import Pending

open Aeneas Aeneas.Std Result gate

namespace Ticket

def routes (e : owners.Endpoint) (k : Std.U64) : Prop :=
  e.readers = ok ((k, k), (k, k)) ∧ e.armed = ok (k, k, k) ∧
    e.cancel = ok k ∧ owners.disconnect e = ok k

theorem owners (e : owners.Endpoint) : routes e e.pending := by
  simp [routes, owners.Endpoint.readers, owners.Endpoint.armed, owners.Endpoint.cancel, owners.disconnect,
    owners.wait, owners.send, owners.register, owners.cancel, owners.spawn_wait, owners.finish,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    std.sync.poison.mutex.Mutex.lock, core.result.Result.unwrap,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref]

def put (maps : Std.U64 → PendingMap) (key : Std.U64) (p : PendingMap) :=
  fun k => if k = key then p else maps k

theorem independent {T : Type} (old new : gate.owners.Endpoint)
    (distinct : old.pending ≠ new.pending) (maps : Std.U64 → PendingMap)
    (id : Std.I64) (stop : Nat) (stale reply : core.result.Result T (gate.proto.message.ErrorCode × String)) :
    ∃ left right blank c active cleared next,
      routes old left ∧ routes new right ∧ left ≠ right ∧
      gate.fresh = ok blank ∧ state blank = V2.Pending.empty ∧
      gate.register blank id stop stop = ok ((c, stop), active) ∧
      c.id = id ∧ c.serial.val = 1 ∧
      gate.disconnect active = ok cleared ∧
      let after := put (put maps left cleared) right active
      gate.finished (after left) c stale = ok (none, cleared) ∧
      gate.finished (after right) c reply = ok (some (id, reply), next) ∧
      (state next).active id.val = none ∧
      ∀ other, other ≠ left → other ≠ right → after other = maps other := by
  obtain ⟨blank, init, zero⟩ := initial
  have small : blank.serial.val = 0 := congrArg V2.Pending.State.serial zero
  obtain ⟨c, active, issued, _, actual⟩ := register blank id stop (by rw [small]; scalar_tac)
  rw [zero] at actual
  obtain ⟨same, live⟩ := Prod.mk.inj actual
  have key : c.id = id := IScalar.eq_of_val_eq (congrArg V2.Pending.Claim.id same)
  have one : c.serial.val = 1 := congrArg V2.Pending.Claim.generation same
  obtain ⟨cleared, call, dead⟩ := clear active
  have lost := resolve cleared c stale
  have won := resolve active c reply
  simp [dead, V2.Pending.disconnect] at lost
  simp [live, key, one, V2.Pending.empty] at won
  obtain ⟨next, answer, consumed⟩ := won
  refine ⟨_, _, _, _, _, cleared, next, owners old, owners new, distinct, init, zero, issued, key, one,
    call, ?_, ?_, ?_, ?_⟩
  · simpa [put, distinct, gate.finished] using lost
  · simpa [put, gate.finished] using answer
  · simp [consumed, V2.Pending.remove]
  · intro other neOld neNew
    simp [put, neOld, neNew]

end Ticket

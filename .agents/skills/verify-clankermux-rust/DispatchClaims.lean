import DispatchDeferred
import V2.CallErrors

open Aeneas Aeneas.Std Result
open V2.Dispatch

namespace Operation

variable {T : Type}

theorem cancel (pending : gate.PendingMap) (active : Bool) (caller : Std.I64)
    (p : gate.proto.message.CancelParams) (answers : gate.Answers gate.proto.message.Cancelled) :
    let live := ((Ticket.state pending).active p.id.val).isSome
    let target : Option (Std.I64 × gate.proto.message.ErrorCode) :=
      if live then some (p.id, .Cancelled) else none
    ∃ next,
      gate.cancelling pending caller p = ok ((caller, target, ⟨live⟩), next) ∧
      gate.invoke none active caller (.Cancel p) {answers with cancelled := ⟨live⟩} =
        ok (.Ok (.Reply caller ⟨live⟩), some (some caller, .Cancel p, .Direct), active) ∧
      (Ticket.cancelResult caller.val target ⟨live⟩, Ticket.state next) =
        V2.Pending.cancel (Ticket.state pending) caller.val p.id.val := by
  intro live target
  obtain ⟨reply, result, next, ran, spec⟩ := Ticket.cancelling pending caller p
  suffices same : reply = target ∧ result.cancelled = live by
    obtain ⟨eq, found⟩ := same
    have exactResult : result = ⟨live⟩ := by cases result; simp_all
    rw [exactResult, eq] at ran spec
    exact ⟨next, ran, by simp [gate.invoke, gate.observe, gate.«using»], spec⟩
  have entries := congrArg Prod.fst spec
  unfold target live
  rw [V2.Pending.cancel] at entries
  cases h : ((Ticket.state pending).active p.id.val).isSome
  all_goals rcases reply with (_ | ⟨key, code⟩)
  all_goals simp [Ticket.cancelResult, h] at entries ⊢
  · exact entries
  · exact ⟨IScalar.eq_of_val_eq entries.1, by cases code <;> simp [Admission.error] at entries ⊢, entries.2.2⟩

theorem cancelTarget (pending : gate.PendingMap) (active : Bool) (caller : Std.I64)
    (p : gate.proto.message.CancelParams) (answers : gate.Answers gate.proto.message.Cancelled)
    (target : V2.Method) (armed : Bool) (eligible : V2.Pending.cancellable target armed)
    (generation : Nat) (live : (Ticket.state pending).active p.id.val = some generation) :
    ∃ next,
      gate.cancelling pending caller p = ok ((caller, some (p.id, .Cancelled), ⟨true⟩), next) ∧
      gate.invoke none active caller (.Cancel p) {answers with cancelled := ⟨true⟩} =
        ok (.Ok (.Reply caller ⟨true⟩), some (some caller, .Cancel p, .Direct), active) ∧
      Ticket.state next = V2.Pending.remove (Ticket.state pending) p.id.val ∧
      failureAt target .cancellation .cancelled ∧ ¬failureAt target .completion .cancelled := by
  obtain ⟨next, action, result, state⟩ := cancel pending active caller p answers
  simp only [V2.Pending.winner _ _ _ _ live, live, Option.isSome_some, ↓reduceIte] at action result state
  refine ⟨next, action, result, congrArg Prod.snd state, ?_⟩
  cases target <;> simp [failureAt, completionFailure, V2.Pending.cancellable] at eligible ⊢

theorem readers (pending : gate.PendingMap) (active : Bool) (id : Std.I64) (stop : Nat)
    (room : pending.serial.val < Std.U64.max) (answers : gate.Answers T)
    (wait : gate.proto.message.WaitParams) (follow : gate.proto.message.FollowParams) :
    ∃ claim next,
      gate.invoke none active id (.Wait wait) {answers with status := .Ok ()} =
        ok (.Ok (.Later id), some (some id, .Wait wait, .Direct), active) ∧
      gate.wait_ticket pending id stop stop = ok ((claim, stop), next) ∧
      gate.invoke none active id (.Follow follow) answers =
        ok (.Ok (.Later id), some (some id, .Follow follow, .Direct), active) ∧
      gate.follow_ticket pending id stop stop = ok ((claim, stop), next) ∧
      claim.id = id ∧ claim.serial.val = pending.serial.val + 1 ∧
      (Ticket.state next).active id.val = some claim.serial.val ∧
      (Ticket.state next).serial ≠ (Ticket.state pending).serial := by
  obtain ⟨claim, next, launched, _, matched⟩ := Ticket.register pending id stop room
  obtain ⟨key, locked⟩ := Prod.mk.inj matched
  have fields := congrArg V2.Pending.Claim.id key
  have serial := congrArg V2.Pending.Claim.generation key
  change claim.id.val = id.val at fields
  change claim.serial.val = pending.serial.val + 1 at serial
  refine ⟨claim, next, ?_, launched, ?_, launched, IScalar.eq_of_val_eq fields, serial, ?_, ?_⟩
  · simp [gate.invoke, gate.observe, gate.«using», core.result.Result.Insts.CoreOpsTry.branch]
  · simp [gate.invoke, gate.observe, gate.«using»]
  · rw [locked, serial]; simp [Ticket.state]
  · rw [locked]; simp

theorem registeredCompletion (pending : gate.PendingMap) (active : Bool) (id : Std.I64) (stop : Nat)
    (room : pending.serial.val < Std.U64.max) (answers : gate.Answers T) (out : Delivery T)
    (wait : gate.proto.message.WaitParams) (follow : gate.proto.message.FollowParams) :
    ∃ claim next last,
      gate.invoke none active id (.Wait wait) {answers with status := .Ok ()} =
        ok (.Ok (.Later id), some (some id, .Wait wait, .Direct), active) ∧
      gate.wait_ticket pending id stop stop = ok ((claim, stop), next) ∧
      gate.invoke none active id (.Follow follow) answers =
        ok (.Ok (.Later id), some (some id, .Follow follow, .Direct), active) ∧
      gate.follow_ticket pending id stop stop = ok ((claim, stop), next) ∧
      gate.finished next claim out = ok (some (id, out), last) ∧
      Ticket.state last = V2.Pending.remove (Ticket.state next) id.val ∧
      gate.finished last claim out = ok (none, last) := by
  obtain ⟨claim, next, waiting, started, following, launched, same, _, live, _⟩ :=
    readers pending active id stop room answers wait follow
  have sent := completion next claim out
  rw [same, ite_eq_left live] at sent
  obtain ⟨last, actual, consumed⟩ := sent
  have late := completion last claim out
  rw [same, ite_eq_right (by simp [consumed, V2.Pending.remove])] at late
  exact ⟨_, _, _, waiting, started, following, launched, actual, consumed, late⟩

end Operation

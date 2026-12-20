import ChannelInput
import Pending
import WriteProof

open Aeneas Aeneas.Std Result

open InputProof Receive

namespace Offer

def disposition : Reply → core.result.Result Unit gate.proto.message.ErrorCode
  | .Ok _ => .Ok ()
  | .Err (e, _) => .Err e

theorem endpoints (bytes : Bytes) (sender receiver : Nat) :
    gate.handoff bytes (sender, receiver) = ok ((bytes, some sender), receiver) := rfl

theorem submitted (s : input.Session) (bytes : Bytes) (done : Nat)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : witness s accept) :
    let attempt := V2.Input.enqueue (path s).1 (path s).2 (seen s) (data bytes (some done)) accept
    ∃ unit r after code,
      gate.handoff bytes (done, done) = ok (unit, done) ∧ unit = (bytes, some done) ∧
      s.queue_input unit.1 unit.2 = ok (r, after) ∧
      result (liveEndpoint (path s).1) r = some attempt.1 ∧ seen after = attempt.2 ∧
      convert r = some code ∧ accepted code = attempt.1.isOk ∧ errorCode code = effectCode attempt.1 ∧
      (∀ e, attempt.1 = .error e → after = s) := by
  intro attempt
  obtain ⟨r, after, called, effect, unchanged⟩ := enqueue s bytes (some done) accept sent
  have both : result (liveEndpoint (path s).1) r = some attempt.1 ∧ seen after = attempt.2 := Prod.mk.inj effect
  obtain ⟨code, converted, success, same, _⟩ := converted _ _ both.1
  exact ⟨(bytes, some done), _, _, _, endpoints _ _ _, rfl, called, both.1, both.2, converted, success, same,
    fun e fail => unchanged e (both.1.trans (congrArg some fail))⟩

theorem schedule {W T C : Type} (s : input.Session) (bytes : Bytes) (done : Nat)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : witness s accept)
    (p : gate.PendingMap) (id : Std.I64) (arm : Option (W × T)) (cursor : C) (stop : Nat)
    (fits : V2.Input.attempt (path s).1 accept (data bytes (some done)) = .ok () →
      arm.isSome → p.serial.val < Std.U64.max) :
    let attempt := V2.Input.enqueue (path s).1 (path s).2 (seen s) (data bytes (some done)) accept
    let transfer := V2.Pending.queued (Ticket.state p) id.val cursor arm
    ∃ unit r after code request,
      gate.handoff bytes (done, done) = ok (unit, done) ∧ unit = (bytes, some done) ∧
      s.queue_input unit.1 unit.2 = ok (r, after) ∧
      result (liveEndpoint (path s).1) r = some attempt.1 ∧ seen after = attempt.2 ∧
      convert r = some code ∧ gate.after_queue id arm (disposition code) = ok request ∧
      match attempt.1 with
      | .error e => ∃ cause, request = .Err cause ∧ Admission.error cause = e ∧ after = s
      | .ok _ =>
        disposition code = .Ok () ∧ request = .Ok (if arm.isSome then some id else none) ∧
        ∃ token next, Ticket.initiate p id stop arm = ok (token, next) ∧
          Ticket.state next = transfer.2 ∧
          ∀ written : core.result.Result Unit Unit, ∃ out,
            gate.after_write id cursor arm token written = ok out ∧
            Ticket.progress out =
              V2.Pending.acknowledge transfer.1 (match written with | .Ok _ => true | .Err _ => false) := by
  intro attempt transfer
  obtain ⟨unit, r, after, code, call, pair, queued, observed, state, typed, success, error, same⟩ :=
    submitted s bytes done accept sent
  refine ⟨unit, r, after, code, _, call, pair, queued, observed, state, typed, Ticket.queue _ _ _, ?_⟩
  change accepted code = attempt.1.isOk at success
  change errorCode code = effectCode attempt.1 at error
  cases branch : attempt.1 with
  | error cause =>
    rw [branch] at success error
    rcases code with (_|⟨e,_⟩)
    · simp [accepted, Except.isOk, Except.toBool] at success
    · exact ⟨e, rfl, Option.some.inj error, same cause branch⟩
  | ok _ =>
    rw [branch] at success
    rcases code with (_|_)
    · exact ⟨rfl, rfl, Ticket.acknowledged _ _ _ _ _ (fits branch)⟩
    · simp [accepted, Except.isOk, Except.toBool] at success

abbrev Written := core.result.Result Unit Unit

def observation (receiver : Nat) (c : pty_writer.Completion) : Option Written :=
  if c.key = receiver ∧ c.open then some (if c.calls.val = 1 then .Ok () else .Err ()) else none

theorem ack (done : Nat) (finished available : Bool) :
    observation done (WriteProof.completion finished (done, available)) =
      if available then some (if finished then .Ok () else .Err ()) else none := by
  cases finished <;> cases available <;> simp [observation, WriteProof.completion, WriteProof.count]

theorem unrelated (receiver : Nat) (c : pty_writer.Completion) (other : c.key ≠ receiver) :
    observation receiver c = none := by simp [observation, other]

def receipt (unit : InputProof.Bytes × Option Nat) (item : input.InputUnit) : Prop :=
  item.bytes = unit.1 ∧ item.done = unit.2 ∧ item.permit = unit.1.val.length

theorem queuedWrite {W T C : Type}
    (s : input.Session) (bytes : InputProof.Bytes) (done : Nat)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : witness s accept)
    (admitted : V2.Input.attempt (path s).1 accept (InputProof.data bytes (some done)) = .ok ())
    (p : gate.PendingMap) (id : Std.I64) (arm : Option (W × T)) (cursor : C) (stop : Nat)
    (fits : arm.isSome → p.serial.val < Std.U64.max)
    (item : input.InputUnit) (received : receipt (bytes, some done) item)
    (m : pty_writer.Writer) (script rest : List pty_writer.Step) (available : Nat → Bool)
    (program : m.steps.val.reverse = script ++ rest)
    {writes : List (List UInt8)} {finished : Bool}
    (valid : V2.Input.Run (InputProof.octets bytes) 0 (script.map WriteProof.step) writes finished)
    (room : m.writes.val.length + script.length ≤ Std.Usize.max) :
    let transfer := V2.Pending.queued (Ticket.state p) id.val cursor arm
    ∃ unit r after code request token next last completion,
      gate.handoff bytes (done, done) = ok (unit, done) ∧ receipt unit item ∧
      s.queue_input unit.1 unit.2 = ok (r, after) ∧
      InputProof.result (liveEndpoint (path s).1) r = some (.ok ()) ∧
      InputProof.seen after = V2.Input.note (InputProof.data bytes (some done))
        (path s).2 (InputProof.seen s) ∧
      convert r = some code ∧ disposition code = .Ok () ∧
      gate.after_queue id arm (disposition code) = ok request ∧
      request = .Ok (if arm.isSome then some id else none) ∧
      Ticket.initiate p id stop arm = ok (token, next) ∧ Ticket.state next = transfer.2 ∧
      pty_writer.write_input m item.bytes 0#usize (item.done.map fun key =>
        WriteProof.completion false (key, available key)) =
        ok (last, WriteProof.count finished, some completion) ∧
      last.steps.val.reverse = rest ∧ WriteProof.log last.writes = WriteProof.log m.writes ++ writes ∧
      completion.key = done ∧ completion.calls = WriteProof.count finished ∧
      observation done completion =
        (if available done then some (if finished then .Ok () else .Err ()) else none) ∧
      ∀ observed, observation done completion = some observed → ∃ out,
        gate.after_write id cursor arm token observed = ok out ∧
        Ticket.progress out = V2.Pending.acknowledge transfer.1 finished := by
  intro transfer
  obtain ⟨unit, r, after, code, request, handoff, pair, queued, exactResult, state, converted,
    registered, branches⟩ := schedule s bytes done accept sent p id arm cursor stop (fun _ => fits)
  simp only [V2.Input.enqueue, admitted] at exactResult state branches
  obtain ⟨okResult, wanted, token, next, initiated, matched, progress⟩ := branches
  obtain ⟨last, wrote, remains, logged, _⟩ :=
    WriteProof.write bytes m (some (done, available done)) script rest program valid room
  refine ⟨unit, r, after, code, request, token, next, last, WriteProof.completion finished (done, available done),
    handoff, pair.symm ▸ received, queued, exactResult, state, converted, okResult, registered, wanted,
    initiated, matched, ?_, remains, logged, rfl, rfl, ack _ _ _, ?_⟩
  · rcases received with ⟨same, who, _⟩
    rw [same, who]
    exact wrote
  · intro observed h
    rw [ack] at h
    cases havail : available done <;> cases finished <;> simp [havail] at h
    all_goals subst observed; exact progress _

end Offer

namespace Offer.Example

def bytes : InputProof.Bytes := .from [97#u8, 98#u8] (by scalar_tac)
def done := 42

def accept (data : V2.Input.UnitData) (permit : Nat) :=
  data.bytes == [97, 98] && data.done == some done && permit == 2

def session : input.Session :=
  ⟨.Live ⟨⟨41#u64⟩, some ⟨⟨fun unit =>
    accept (InputProof.data unit.bytes unit.done) unit.permit, some 2⟩⟩⟩, none, some 38#u64, false⟩

private theorem sent : Receive.witness session accept := by
  intro l p running _ present
  cases running; cases present
  intro unit; rfl

private theorem admitted :
    V2.Input.attempt (Receive.path session).1 accept (InputProof.data bytes (some done)) = .ok () := by
  simp [Receive.path, session, InputProof.endpoint, V2.Input.attempt, V2.Input.push,
    V2.Input.reserve, accept, InputProof.data, InputProof.octets, bytes]

def item : input.InputUnit := ⟨bytes, 2, some done⟩
def script : List pty_writer.Step := [.Written 1#usize, .Stall, .Written 1#usize]
def master : pty_writer.Writer := ⟨.from script.reverse (by simp [script]; scalar_tac), .new _⟩

def connected (available : Bool) (key : Nat) := if key = done then available else !available

theorem cancelled (available : Bool) :
    ∃ p arm unit r after code old registered reply found cleared fresh reused last completion,
      gate.fresh = ok p ∧ gate.arm_send (some ⟨.Ok true, some (5#u64)⟩) = ok (.Ok arm) ∧
      gate.handoff bytes (done, done) = ok (unit, done) ∧ receipt unit item ∧
      session.queue_input unit.1 unit.2 = ok (r, after) ∧ InputProof.result true r = some (.ok ()) ∧
      Receive.convert r = some code ∧
      gate.after_queue (7#i64) arm (disposition code) = ok (.Ok (some (7#i64))) ∧
      Ticket.initiate p (7#i64) 11 arm = ok (some (old, 11), registered) ∧
      gate.cancelling registered (8#i64) ⟨7#i64⟩ = ok ((8#i64, reply, found), cleared) ∧
      Ticket.cancelResult 8 reply found = [.reject 7 .cancelled, .cancelled 8 true] ∧
      gate.wait_ticket cleared (7#i64) 12 12 = ok ((fresh, 12), reused) ∧ old.serial ≠ fresh.serial ∧
      pty_writer.write_input master item.bytes 0#usize (some (WriteProof.completion false (done, available))) =
        ok (last, 1#usize, some completion) ∧
      WriteProof.log last.writes = [[97, 98], [98], [98]] ∧
      completion.key = done ∧ completion.calls = 1#usize ∧
      observation 7 completion = none ∧
      observation done completion = (if available then some (.Ok ()) else none) ∧
      (∀ observed, observation done completion = some observed →
        gate.after_write (7#i64) (41#u64) arm (some (old, 11)) observed =
          ok (.Spawn (old, 11) true (some 5000000) (41#u64)) ∧
        ∃ late, gate.sent (41#u64) (.Ok true) = ok late ∧ gate.finish reused old late = ok (none, reused)) ∧
      ∃ final, gate.finish reused fresh (.Ok false) = ok (some (7#i64, .Ok false), final) ∧
        (Ticket.state final).active 7 = none := by
  obtain ⟨p, opened, empty⟩ := Ticket.initial
  have room : p.serial.val + 2 ≤ Std.U64.max := by
    have initial : p.serial.val = 0 := congrArg V2.Pending.State.serial empty
    simp [initial, U64.max_eq]
  obtain ⟨arm, old, registered, reply, found, cleared, fresh, reused, late, final,
      armed, initiated, canceled, noticed, again, distinct, spawn, waited, ignored, won, erased⟩ :=
    Ticket.sendReuse p (7#i64) (8#i64) true (some (5#u64)) (41#u64) (.Ok true) false 11 12 room
  have armedSome : arm.isSome = true := by
    simp only [Ticket.arm, ok.injEq, core.result.Result.Ok.injEq] at armed
    rw [← armed]; rfl
  have valid : V2.Input.Run (InputProof.octets bytes) 0 (script.map WriteProof.step)
      [[97, 98], [98], [98]] true := by
    simp only [InputProof.octets, bytes, script, WriteProof.step, List.map_cons, List.map_nil]
    exact .progress (by decide) (by decide) (.blocked (by decide) (.progress (by decide) (by decide) .complete))
  obtain ⟨unit, r, after, code, request, token, next, last, completion, handoff, received,
      queued, result, _, converted, _, requested, selected, started, _, written, _, logged, key, calls,
      observed, answer⟩ :=
    queuedWrite session bytes done accept sent admitted p (7#i64) arm (41#u64) 11
      (fun _ => by omega) item ⟨rfl, rfl, rfl⟩ master script [] (connected available)
      (by simp [master]) valid (by simp [master, script, alloc.vec.Vec.new]; scalar_tac)
  simp only [item, Option.map, connected, ite_true] at written observed
  have unrelatedId : observation 7 completion = none := unrelated _ _ (by rw [key]; decide)
  rw [armedSome] at selected
  rw [initiated, ok.injEq] at started
  cases started
  refine ⟨p, arm, unit, r, after, code, old, registered, reply, found, cleared, fresh, reused, last,
    completion, opened, armed, handoff, received, queued, result, converted, requested.trans (congrArg ok selected),
    initiated, canceled, noticed, again, distinct, written, logged, key, calls, unrelatedId, observed, ?_, final, won, erased⟩
  intro signal seen
  rw [observed] at seen
  cases available <;> simp at seen
  subst signal
  exact ⟨spawn, late, waited, ignored⟩

end Offer.Example

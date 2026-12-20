import V2.Input
import Queue.Funs
import Conn
open Aeneas Aeneas.Std Result input

namespace InputProof

abbrev Bytes := alloc.vec.Vec Std.U8
abbrev ResultCode := core.result.Result Unit (input.proto.message.ErrorCode × String)

abbrev octets (bytes : Bytes) := bytes.val.map (fun x => UInt8.ofBitVec x.bv)

def data (bytes : Bytes) (done : Option Nat) : V2.Input.UnitData :=
  ⟨octets bytes, done⟩

theorem unitFields (bytes : Bytes) (done : Option Nat) :
    (data bytes done).bytes.map UInt8.toBitVec = bytes.val.map (fun x => x.bv) ∧
    (data bytes done).done = done := by
  refine ⟨?_, rfl⟩
  change (octets bytes).map UInt8.toBitVec = _
  rw [octets, List.map_map]
  rfl

theorem distinctCallbacks (bytes : Bytes) {first second : Nat} (different : first ≠ second) :
    data bytes (some first) ≠ data bytes (some second) := by
  intro same
  have h := congrArg V2.Input.UnitData.done same
  rw [(unitFields _ _).2, (unitFields _ _).2] at h
  exact different (Option.some.inj h)

def result (active : Bool) : ResultCode → Option (Except V2.ErrorCode Unit)
  | .Ok () => some (.ok ())
  | .Err (.NotRunning, text) =>
    if text = V2.Input.notRunning active then some (.error .notRunning) else none
  | .Err (.InputOverflow, text) =>
    if text = V2.Input.overflow then some (.error .inputOverflow) else none
  | .Err _ => none

theorem notRunning (active : Bool) (text : String) :
    result active (.Err (.NotRunning, text)) = some (.error .notRunning) ↔
      text = V2.Input.notRunning active := by
  simp [result]

theorem overflow (active : Bool) (text : String) :
    result active (.Err (.InputOverflow, text)) = some (.error .inputOverflow) ↔
      text = V2.Input.overflow := by
  simp [result]

def observed (tx : InputUnit → Bool) (accept : V2.Input.UnitData → Nat → Bool) : Prop :=
  ∀ u : InputUnit, tx u = accept (data u.bytes u.done) u.permit

theorem offer (q : InputQueue) (bytes : Bytes) (done : Option Nat)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : observed q.tx accept) :
    ∃ r, q.push bytes done = ok r ∧ result true r = some (V2.Input.push q.permits accept (data bytes done)) := by
  have cast := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
    (alloc.vec.Vec.len bytes)
  obtain ⟨res, run, fits, tooBig⟩ := specResult cast
  change ∀ u : InputUnit, q.tx u = accept (data u.bytes u.done) u.permit at sent
  rw [InputQueue.push, run]
  unfold V2.Input.push
  have len : (data bytes done).bytes.length = (alloc.vec.Vec.len bytes).val := by simp [data, octets]
  rw [len]
  have max : 2^32 - 1 = Std.U32.max := by rw [Std.U32.max_eq]; decide +kernel
  by_cases room : (alloc.vec.Vec.len bytes).val ≤ Std.U32.max
  case' neg =>
    rw [tooBig (by omega)]
    simp only [V2.Input.reserve, max, room, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]
  case' pos =>
    obtain ⟨n, rfl, size⟩ := fits room
    simp only [V2.Input.reserve, max, room, decide_true, Bool.true_and]
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      input.alloc.sync.Arc.Insts.CoreCloneClone.clone,
      input.tokio.sync.semaphore.Semaphore.try_acquire_many_owned, size]
    cases avail : q.permits
    case' some free => by_cases enough : bytes.val.length ≤ free
    all_goals cases send : accept (data bytes done) bytes.val.length
  all_goals simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    input.tokio.sync.mpsc.unbounded.UnboundedSender.send, result,
    InputQueue.push.closure_3.Insts.CoreOpsFunctionFnOnceTupleSendErrorInputUnitPairErrorCodeString.call_once,
    InputQueue.push.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryAcquireErrorPairErrorCodeString.call_once,
    InputQueue.push.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorPairErrorCodeString.call_once,
    InputQueue.push.closure.Insts.CoreOpsFunctionFnTuplePairErrorCodeString.call,
    closed_pty, core.convert.IntoFrom.into, input.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    Rendezvous.bytesRoundtrip, V2.Input.overflow, V2.Input.notRunning, *]

def endpoint (live : Live) : V2.Input.Endpoint :=
  match live.pty with
  | none => .noPty
  | some p => .queue p.input.permits

theorem bridge (live : Live) (bytes : Bytes) (done : Option Nat)
    (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ p, live.pty = some p → observed p.input.tx accept) :
    ∃ r, live.push_input bytes done = ok r ∧
      result true r = some (V2.Input.attempt (endpoint live) accept (data bytes done)) := by
  cases pty : live.pty with
  | none =>
    simp [Live.push_input, pty, endpoint, V2.Input.attempt, result, input.core.option.Option.as_ref,
      core.option.Option.ok_or_else,
      Live.push_input.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
      closed_pty, core.convert.IntoFrom.into, input.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      Rendezvous.bytesRoundtrip, V2.Input.notRunning,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some p =>
    obtain ⟨r, run, eq⟩ := offer p.input bytes done accept (sent p pty)
    simp [Live.push_input, pty, endpoint, V2.Input.attempt, input.core.option.Option.as_ref,
      core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
      run, eq]

def seen (s : Session) : V2.Input.Seen :=
  ⟨s.input_offset.map UScalar.val, s.touched⟩

theorem stateFields (s : Session) (live : Live) :
    (seen s).offset = s.input_offset.map UScalar.val ∧ (seen s).touched = s.touched ∧
    (live.pty = none → endpoint live = .noPty) ∧
    (∀ p, live.pty = some p → endpoint live = .queue p.input.permits) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro missing
    rw [endpoint, missing]
  · intro p present
    rw [endpoint, present]

theorem queue (s : Session) (live : Live) (running : s.body = .Live live) (active : s.exited_at = none)
    (bytes : Bytes) (done : Option Nat) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ p, live.pty = some p → observed p.input.tx accept) :
    ∃ r after, s.queue_input bytes done = ok (r, after) ∧
      (result true r, seen after) = (V2.Input.enqueue (endpoint live) live.stream.offset.val
        (seen s) (data bytes done) accept).map some id ∧
      (∀ e, result true r = some (.error e) → after = s) := by
  obtain ⟨r, send, eq⟩ := bridge live bytes done accept sent
  simp only [Session.queue_input, Session.running, running, active, alloc.vec.Vec.is_empty,
    send, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold V2.Input.enqueue
  cases r with
  | Ok _ =>
    simp only [result, Option.some.injEq] at eq
    rw [← eq]
    cases view : bytes.val <;>
      simp [result, Session.touch, input.Stream.impl.offset, seen, V2.Input.note,
        data, octets, view]
  | Err e =>
    generalize call : V2.Input.attempt (endpoint live) accept (data bytes done) = denied at eq ⊢
    cases denied with
    | ok u => rcases e with ⟨code, msg⟩; cases code <;> simp [result] at eq
    | error code =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        eq]

theorem inactive (s : Session) (idle : ∀ live, s.body = .Live live → s.exited_at ≠ none)
    (bytes : Bytes) (done : Option Nat) (accept : V2.Input.UnitData → Nat → Bool) (off : Nat) :
    ∃ r, s.queue_input bytes done = ok (r, s) ∧
      (result false r, seen s) = (V2.Input.enqueue .inactive off (seen s) (data bytes done) accept).map some id := by
  cases b : s.body <;> cases e : s.exited_at
  · exact (idle _ b e).elim
  all_goals simp [Session.queue_input, Session.running, b, e, result, V2.Input.enqueue, V2.Input.attempt, core.convert.IntoFrom.into,
    input.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip, V2.Input.notRunning,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem receiverGone (s : Session) (live : Live) (p : PtyIo) (free : Nat)
    (running : s.body = .Live live) (active : s.exited_at = none)
    (kept : live.pty = some p) (limit : p.input.permits = some free)
    (dropped : ∀ u, p.input.tx u = false) (bytes : Bytes) (done : Option Nat) :
    ∃ r, s.queue_input bytes done = ok (r, s) ∧
      result true r = some (.error (V2.Input.rejection free bytes.val.length)) := by
  obtain ⟨r, after, run, view, stayed⟩ :=
    queue s live running active bytes done (fun _ _ => false) (by
      intro q h
      rw [kept] at h
      cases h
      exact dropped)
  simp only [endpoint, kept, limit, V2.Input.receiverGone] at view
  have verdict := congrArg Prod.fst view
  simp only [data, octets, List.length_map, Prod.map_fst] at verdict
  rw [stayed _ verdict] at run
  exact ⟨r, run, verdict⟩

end InputProof

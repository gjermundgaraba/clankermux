import Signals.Holders
import Life
open Aeneas Aeneas.Std Result signals V2.Signals alloc.vec

set_option maxHeartbeats 1400000

namespace SignalProof

abbrev Row := Str × Std.I32

def project (r : Row) := (signals.os.text r.1, r.2.val)

def legal (r : Row) : Bool :=
  signals.os.bytes r.1 == bytes (signals.os.text r.1) && 1 ≤ r.2.val && r.2.val ≤ 31

set_option maxRecDepth 4096 in
theorem table : SIGNALS.val.map project = names .linux ∧ SIGNALS.val.all legal = true := by
  decide +kernel

private theorem search (c : Type) (f : core.ops.function.FnMut c Row Bool) (state : c)
    (test : String × Int → Bool)
    (h : ∀ r, legal r = true → f.call_mut state r = ok (test (project r), state))
    (xs : List Row) (valid : xs.all legal = true) :
    ∃ found, signals.os.search f xs state = ok found ∧
      found.map project = (xs.map project).find? test ∧
      ∀ r ∈ found, legal r = true := by
  induction xs with
  | nil => exact ⟨none, rfl, rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    rw [signals.os.search, h x valid.1]
    cases he : test (project x) with
    | true => exact ⟨some x, by simp, by simp [he], by simpa using valid.1⟩
    | false =>
      obtain ⟨out, run, m, all⟩ := ih valid.2
      exact ⟨out, by simpa using run, by simpa [he] using m, all⟩

private theorem strip (s : Str) : ∃ r, signals.os.strip s (toStr "SIG") = ok r ∧
    signals.os.bytes (r.getD s) = bare (signals.os.bytes s) := by
  have hs : signals.os.bytes (toStr "SIG") = bytes "SIG" := by decide +kernel
  have hl : (bytes "SIG").length = 3 := by decide +kernel
  unfold signals.os.strip bare
  refine ⟨_, rfl, ?_⟩
  split <;> rename_i h <;> rw [hs] at h
  · simp only [h, ite_true]
    simp only [Option.getD, signals.os.bytes, Slice.from_val, List.map_drop]
    rw [show ((Slice.val (toStr "SIG")).map fun b => UInt8.ofNat b.val).length = 3 from (congrArg List.length hs).trans hl]
  · simp [h]

theorem byName (s : Str) :
    ∃ n, signal_by_name SIGNALS s = ok n ∧ n.map (·.val) = number .linux (signals.os.bytes s) := by
  obtain ⟨r, pre, hp⟩ := strip s
  obtain ⟨out, run, ans, good⟩ := search _
    signal_by_name.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared3StrI32Bool
    (r.getD s) (fun row => bytes row.1 == bare (signals.os.bytes s))
    (by
      rintro ⟨a, b⟩ h
      have hv : signals.os.bytes a = bytes (signals.os.text a) := by simp [legal] at h; exact h.1
      simp [signal_by_name.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared3StrI32Bool.call_mut,
        compareBytes, hp, hv, project])
    SIGNALS.val table.2
  rw [table.1] at ans
  unfold number
  rw [← ans]
  unfold signal_by_name
  rw [pre]
  have step : signals.os.find
      signal_by_name.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared3StrI32Bool
      SIGNALS (core.option.Option.unwrap_or r s) = ok out := by
    cases r <;> exact run
  simp only [bind_ok, lift, step]
  cases out with
  | none => exact ⟨none, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual], rfl⟩
  | some x =>
    have h := good x rfl
    simp [legal] at h
    rcases x with ⟨a,b⟩
    exact ⟨some b, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      rustix.signal.Signal.from_named_raw, h.2.1, h.2.2], rfl⟩

theorem byNumber (n : Std.I32) :
    signal_name SIGNALS n = ok (nameOf .linux n.val) := by
  obtain ⟨out, run, ans, _⟩ := search _
    signal_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShared2StrI32Bool
    n (fun row => row.2 == n.val)
    (by
      rintro ⟨a,b⟩ _
      simp [signal_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShared2StrI32Bool.call_mut,
        project, show b = n ↔ b.val = n.val from ⟨congrArg IScalar.val, IScalar.val_eq_imp b n⟩]
      by_cases h : b.val = n.val <;> simp [h])
    SIGNALS.val table.2
  rw [table.1] at ans
  unfold nameOf signal_name signals.os.find
  rw [run, ← ans]
  rw [bind_ok]
  rcases out with _ | ⟨_, _⟩ <;> rfl

def encodeReap : signals.os.Reap → Reap
  | .Err _ => .failed
  | .Ok (signal, code) => .status (signal.map (·.val)) (code.map (·.val))

def exitValue : proto.message.Exit → V2.Exit
  | .Code n => .code n.val
  | .Signal s => .signal s

def converter : core.ops.function.FnOnce Unit std.process.ExitStatus proto.message.Exit :=
  ⟨fun _ s => signals.exit_of SIGNALS s⟩

theorem reap (r : signals.os.Reap) :
    ∃ e, resolve converter r () = ok e ∧ exitValue e = result .linux (encodeReap r) := by
  rcases r with ⟨⟨_ | n, c⟩⟩ | _
  · cases c <;> simp [resolve, converter, core.result.Result.map_or, signals.exit_of,
      std.process.ExitStatus.Insts.StdOsUnixProcessExitStatusExt.signal,
      std.process.ExitStatus.code, lift, core.option.Option.unwrap_or,
      result, encodeReap, exitValue]
  · simp [resolve, converter, core.result.Result.map_or, signals.exit_of,
      std.process.ExitStatus.Insts.StdOsUnixProcessExitStatusExt.signal, byNumber,
      result, encodeReap, exitValue]
  · exact ⟨.Code (-1)#i32, rfl, rfl⟩

def firstEvent : signals.First → V2.Signals.First
  | .Ready r => .ready (encodeReap r)
  | .Stopped => .stopped

def within (c : signals.os.Child) : Option Reap :=
  match c.during with
  | .Ok r => some (encodeReap r)
  | .Err _ => none

def action : signals.os.Action → Action
  | .command p sig => .command p.val sig.val
  | .timeout d => .timeout d
  | .wait => .wait

theorem supervisor (c : signals.os.Child) (p : Std.I32) (f : signals.First) :
    let decision := V2.Signals.supervise p.val (firstEvent f) (within c) (encodeReap c.after)
    ∃ r next e, signals.supervise c p f = ok (r, next) ∧
      resolve converter r () = ok e ∧
      next.actions.map action = c.actions.map action ++ decision.1 ∧
      encodeReap r = decision.2 ∧ exitValue e = result .linux decision.2 := by
  have plan : ∃ r next, signals.supervise c p f = ok (r, next) ∧
      (next.actions.map action, encodeReap r) =
      (c.actions.map action ++
        (V2.Signals.supervise p.val (firstEvent f) (within c) (encodeReap c.after)).1,
        (V2.Signals.supervise p.val (firstEvent f) (within c) (encodeReap c.after)).2) := by
    rcases c with ⟨_, _ | _, _, _⟩ <;> cases f <;>
      simp [signals.supervise, STOP_AFTER, core.time.Duration.from_secs, signals.os.timeout,
        signals.os.command, signals.os.wait, rustix.signal.Signal.KILL, rustix.signal.Signal.TERM,
        firstEvent, within, V2.Signals.supervise, action, stopNs]
  obtain ⟨r, next, run, eff⟩ := plan
  obtain ⟨e, h, actual⟩ := reap r
  obtain ⟨events, status⟩ := Prod.mk.inj eff
  exact ⟨r, next, e, run, h, events, status, actual.trans (congrArg (result .linux) status)⟩

def pending (a : Attempt) : signals.os.Pending :=
  match a.target with
  | .group p => ⟨true, p, a.signal⟩
  | .process p => ⟨false, p, a.signal⟩

def accept (t : signals.os.Trace) : Accepted := fun a => t.accept (pending a)

def record (t : signals.os.Trace) (xs : List Attempt) :=
  { t with calls := t.calls ++ xs.map pending }

def one (pid : Nat) (g : Bool) (sig : Int) : List Attempt :=
  if validPid pid then [⟨if g then .group pid else .process pid, sig⟩] else []

theorem attempt (t : signals.os.Trace) (pid : Std.U32) (g : Bool) (sig : Std.I32) :
    let calls := one pid.val g sig.val
    signal.closure.Insts.CoreOpsFunctionFnTupleU32BoolMut1TraceBool.call sig (pid, g, t) =
      ok (calls.any (accept t), record t calls) := by
  by_cases fit : pid.val ≤ 2147483647
  · have hv : (IScalar.ofIntCore (ty := .I32) pid.val (by scalar_tac)).val = pid.val :=
      IScalar.ofInt_val_eq _
    by_cases zero : pid.val = 0 <;> cases g <;>
      simp [signal.closure.Insts.CoreOpsFunctionFnTupleU32BoolMut1TraceBool.call,
        I32.Insts.CoreConvertTryFromU32TryFromIntError.try_from, fit, core.result.Result.ok,
        core.option.Option.and_then, P.Insts.CoreOpsFunctionFnOnceTupleI32OptionPid.call_once,
        rustix.pid.Pid.from_raw, hv, signals.os.is_some_and,
        signal.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePidEffect.call_once,
        signals.os.group, signals.os.process, signals.os.Pending.is_ok, signals.os.issue, one, validPid, zero, record, accept, pending]
    all_goals split <;> first | omega | simp [hv]
    all_goals split <;> simp_all [core.result.Result.is_ok]
  · simp [signal.closure.Insts.CoreOpsFunctionFnTupleU32BoolMut1TraceBool.call,
      I32.Insts.CoreConvertTryFromU32TryFromIntError.try_from, fit, core.result.Result.ok,
      core.option.Option.and_then, signals.os.is_some_and, one, validPid, record]

private theorem append (t : signals.os.Trace) (xs ys : List Attempt) :
    record (record t xs) ys = record t (xs ++ ys) := by
  simp [record]

private theorem individualCons (sig : Int) (p : Nat) (ps : List Nat) :
    individual sig (p :: ps) = one p false sig ++ individual sig ps := by
  cases h : validPid p <;> simp [one, individual, h]

private theorem visit (xs : List Std.U32) (bound : xs.length ≤ Std.Usize.max)
    (t : signals.os.Trace) (sig : Std.I32) (seen : Bool) :
    let selected := individual sig.val (xs.map (·.val))
    signal_loop (Vec.from xs bound) t sig seen =
      ok (seen || selected.any (accept t), record t selected) := by
  induction xs generalizing t seen with
  | nil =>
    unfold signal_loop
    rw [loop.eq_1]
    simp [into_iter.IntoIter, signal_loop.body, nextNil, individual, record]
  | cons x xs ih =>
    have b : xs.length ≤ Std.Usize.max := by simp at bound; omega
    unfold signal_loop
    rw [loop.eq_1]
    simp [into_iter.IntoIter, signal_loop.body, nextCons, attempt, individualCons, List.any_append]
    specialize ih b (record t (one x.val false sig.val)) (seen || (one x.val false sig.val).any (accept t))
    unfold signal_loop at ih
    simp [into_iter.IntoIter, signal_loop.body, attempt, append, Bool.or_assoc] at ih
    exact ih

def holders (t : signals.os.Trace) (path : Str) := (t.holders path).val.map (·.val)

theorem route (t : signals.os.Trace) (pgid : Std.U32) (path : Str) (sig : Std.I32) :
    let calls := onFailure sig.val pgid.val (holders t path) (accept t)
    signals.signal t pgid path sig = ok (calls.any (accept t), record t calls) := by
  let g := group sig.val pgid.val
  have h : one pgid.val true sig.val = g := rfl
  unfold signals.signal
  simp only [attempt, bind_ok, h, onFailure, attempts]
  cases success : g.any (accept t)
  · have step := visit (t.holders path).val (t.holders path).property
      (record t g) sig false
    simp only [Vec.val_from, append, Bool.false_or] at step
    simp only [signals.os.holders, IntoIteratorVec.into_iter, bind_ok, List.any_append, Bool.false_eq_true,
      ite_false, show (group sig.val pgid.val).any (accept t) = false from success, Bool.false_or]
    simp [into_iter.IntoIter]
    exact step
  · simp only [ite_true, List.append_nil, show (group sig.val pgid.val).any (accept t) = true from success]
    rfl

def processRow (t : signals.os.Trace) (p : Std.I32) : V2.Signals.Process :=
  ⟨p.val, (t.sid p).val, (t.pgid p).map (·.val)⟩

def sendGroup (s : Int) (p : Int) : Attempt := ⟨.group p, s⟩

def extra (t : signals.os.Trace) (leader sig p : Std.I32) :=
  ((otherGroup leader.val (processRow t p)).map (sendGroup sig.val)).toList

theorem groupStep (t : signals.os.Trace) (leader sig p : Std.I32)
    (xs : List Std.I32) (b : (p :: xs).length ≤ Std.Usize.max)
    (nonnegative : 0 ≤ p.val) :
    signal_command_loop.body leader sig (Vec.from (p :: xs) b) t =
      ok (.cont (Vec.from xs (by simp at b; omega), record t (extra t leader sig p))) := by
  have hs : t.sid p = leader ↔ (t.sid p).val = leader.val :=
    ⟨congrArg IScalar.val, IScalar.val_eq_imp _ _⟩
  cases hg : t.pgid p <;>
    simp [signal_command_loop.body, nextCons, into_iter.IntoIter, signals.os.getsid, signals.os.getpgid,
      rustix.pid.Pid.as_raw_pid, rustix.pid.Pid.from_raw, not_lt.mpr nonnegative,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, rustix.pid.Pid.Insts.CoreCmpPartialEqPid.eq,
      signals.os.kill_process_group, signals.os.issue, hg, hs, record, extra, otherGroup, processRow]
  all_goals split_ifs <;> simp_all [Option.filter]
  split <;> simp_all [pending, sendGroup]

def visits (t : signals.os.Trace) (leader sig : Std.I32) (xs : List Std.I32) :=
  ((xs.map (processRow t)).filterMap (otherGroup leader.val)).map (sendGroup sig.val)

private theorem more (t : signals.os.Trace) (leader sig p : Std.I32) (xs : List Std.I32) :
    visits t leader sig (p :: xs) = extra t leader sig p ++ visits t leader sig xs := by
  unfold visits extra
  cases h : otherGroup leader.val (processRow t p) <;> simp [h]

private theorem scan (xs : List Std.I32) (bound : xs.length ≤ Std.Usize.max)
    (t : signals.os.Trace) (leader sig : Std.I32) (valid : ∀ p ∈ xs, 0 ≤ p.val) :
    signal_command_loop (Vec.from xs bound) t leader sig =
      ok (record t (visits t leader sig xs)) := by
  induction xs generalizing t with
  | nil =>
    have step : signal_command_loop.body leader sig (Vec.from [] bound) t = ok (.done t) := by
      simp [signal_command_loop.body, into_iter.IntoIter, nextNil]
    unfold signal_command_loop
    rw [loop.eq_1]
    simp [step, visits, record]
  | cons p xs ih =>
    have b : xs.length ≤ Std.Usize.max := by simp at bound; omega
    simp at valid
    have step := groupStep t leader sig p xs bound valid.1
    unfold signal_command_loop
    rw [loop.eq_1]
    simp [step, more]
    specialize ih b (record t (extra t leader sig p)) valid.2
    rw [append] at ih
    exact ih

theorem command (t : signals.os.Trace) (leader sig : Std.I32)
    (valid : ∀ p ∈ t.pids.val, 0 ≤ p.val) :
    signal_command t leader sig = ok (record t
      ((groups leader.val (t.pids.val.map (processRow t))).map (sendGroup sig.val))) := by
  let first := [sendGroup sig.val leader.val]
  have step := scan t.pids.val t.pids.property (record t first) leader sig valid
  rw [append] at step
  simp only [Vec.val_from] at step
  simp [signal_command, signals.os.kill_process_group, signals.os.issue, signals.os.pids, IntoIteratorVec.into_iter,
    into_iter.IntoIter]
  exact step

abbrev LiveTarget := V2.Lifecycle.Terminal × Terminal

def selected (r : signals.os.Registry) (id : Str) : Option LiveTarget :=
  observe (Life.slot (r.state.sessions id)) fun n =>
    let s := r.locked n
    (Life.terminal s.session, ⟨s.pgid.val, s.slave⟩)

abbrev lookup := V2.Signals.eligible

def fits (entry : Option LiveTarget) : Prop :=
  ∀ tty, lookup entry = .ok tty → tty.slave.toByteArray.size ≤ Std.U32.max

def found (t : signals.os.Trace) (path : String) : List Nat :=
  if h : path.toByteArray.size ≤ Std.U32.max then holders t (toStr path h) else []

abbrev Outcome :=
  Result (core.result.Result proto.message.Empty (proto.message.ErrorCode × String) × signals.os.Trace)

def conforms (t : signals.os.Trace) (r : Outcome) (want : Reply) : Prop :=
  ∃ actual, r = ok (actual, record t want.effects) ∧
    match actual, want.error with
    | .Ok (), none => True
    | .Err (.NoSuchSession, _), some .noSuchSession
    | .Err (.NotRunning, _), some .notRunning
    | .Err (.InvalidRequest, _), some .invalidRequest
    | .Err (.SignalFailed, _), some .signalFailed => True
    | _, _ => False

def afterName (t : signals.os.Trace) (entry : Option LiveTarget) (sig : Int) : Reply :=
  match lookup entry with
  | .error e => ⟨some e, []⟩
  | .ok tty => answer (onFailure sig tty.pgid (found t tty.slave) (accept t)) (accept t)

theorem send (t : signals.os.Trace) (r : signals.os.Registry) (id : Str) (sig : Std.I32)
    (room : fits (selected r id)) :
    conforms t (send_signal t r id sig) (afterName t (selected r id) sig.val) := by
  have got := Life.get r.state id
  unfold selected observe at room ⊢
  cases located : V2.Lifecycle.get (Life.slot (r.state.sessions id)) with
  | error e =>
    rw [located] at got
    obtain ⟨_, msg, absent⟩ := got
    simp [send_signal, signals.os.Registry.get, absent, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, conforms,
      afterName, lookup, eligible, Except.toOption, record]
  | ok n =>
    rw [located] at got room
    obtain ⟨handle, present, key⟩ := got
    have guard := (Life.classify (r.locked n).session).2.2
    cases active : (Life.terminal (r.locked n).session).running with
    | false =>
      rw [active, ite_eq_right (by decide)] at guard
      obtain ⟨msg, ended⟩ := guard
      simp [send_signal, signals.os.Registry.get, present, key, active, signals.os.Session.running, ended,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, conforms,
        afterName, lookup, eligible, Except.toOption, record]
    | true =>
      rw [active, ite_eq_left rfl] at guard
      obtain ⟨live, _, running⟩ := guard
      have bound := room ⟨(r.locked n).pgid.val, (r.locked n).slave⟩ (by simp [lookup, eligible, Except.toOption, active])
      change (r.locked n).slave.utf8ByteSize ≤ Std.U32.max at bound
      simp [send_signal, signals.os.Registry.get, present, key, active, signals.os.Session.running, running,
        core.result.Result.Insts.CoreOpsTry.branch, alloc.string.String.Insts.CoreCloneClone.clone,
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, bound, route, conforms,
        afterName, lookup, eligible, Except.toOption, answer, found, core.convert.IntoFrom.into,
        signals.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from]
      split <;> simp_all

def observed (entry : Option LiveTarget) (sig : Option Int) (a : Accepted) : Bool :=
  match lookup entry, sig with
  | .ok tty, some n => (group n tty.pgid).any a
  | _, _ => false

def request (nm : Option String) : Request :=
  nm.elim .«end» (fun s => .signal (bytes s))

def call (id : String) (nm : Option String) : Call :=
  nm.elim (.End id) (.Signal id)

private theorem raw (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    signals.os.bytes (toStr s h) = bytes s := by
  simp [toStr, signals.os.bytes, bytes, Function.comp_def]
  suffices h : (fun x : UInt8 => UInt8.ofNat x.toNat) = id by
    change List.map (fun x : UInt8 => UInt8.ofNat x.toNat) s.toByteArray.toList = _
    rw [h, List.map_id]
  ext
  simp

theorem named (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    ∃ n, signal_by_name SIGNALS (toStr s h) = ok n ∧ n.map (·.val) = number .linux (bytes s) := by
  rw [← raw s h]
  exact byName _

private theorem view (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok (toStr s h) := by
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.as_str
  split <;> simp_all

theorem dispatchObserved (t : signals.os.Trace) (r : signals.os.Registry) (id : String) (nm : Option String)
    (len : id.toByteArray.size ≤ Std.U32.max)
    (nameLen : ∀ s ∈ nm, s.toByteArray.size ≤ Std.U32.max)
    (room : fits (selected r (toStr id len))) :
    let entry := selected r (toStr id len)
    let req := request nm
    let present := observed entry (requested .linux req) (accept t)
    conforms t (dispatch SIGNALS t r (call id nm))
      (V2.Signals.control .linux req (lookup entry) (found t) (accept t) present) := by
  have matched (n : Std.I32) (hn : requested .linux (request nm) = some n.val) :
      conforms t (send_signal t r (toStr id len) n)
        (V2.Signals.control .linux (request nm) (lookup (selected r (toStr id len))) (found t) (accept t)
          (observed (selected r (toStr id len)) (requested .linux (request nm)) (accept t))) := by
    have h := send t r (toStr id len) n room
    unfold afterName at h
    unfold V2.Signals.control observed
    rw [hn]
    cases e : lookup (selected r (toStr id len)) <;> rw [e] at h <;> exact h
  cases nm with
  | none =>
    simp [dispatch, call, view id len,
      rustix.signal.Signal.HUP]
    exact matched 1#i32 rfl
  | some s =>
    have b := nameLen s rfl
    obtain ⟨out, run, mapped⟩ := named s b
    change out.map (·.val) = requested .linux (request (some s)) at mapped
    cases out with
    | none =>
      simp [dispatch, call, view s b,
        run, _root_.core.option.Option.ok_or_else,
        dispatch.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
        core.convert.IntoFrom.into, signals.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, V2.Signals.control,
        ← mapped, conforms, record]
    | some n =>
      simp [dispatch, call, view s b, view id len,
        run, _root_.core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch]
      exact matched n mapped.symm

theorem dispatches (t : signals.os.Trace) (r : signals.os.Registry) (id : String) (nm : Option String)
    (len : id.toByteArray.size ≤ Std.U32.max)
    (nameLen : ∀ s ∈ nm, s.toByteArray.size ≤ Std.U32.max)
    (room : fits (selected r (toStr id len))) (present : Bool)
    (accurate : let entry := selected r (toStr id len)
      let sig := requested .linux (request nm)
      match lookup entry, sig with
      | .ok tty, some n => (group n tty.pgid).any (accept t) = present ∨
          individual n (found t tty.slave) = []
      | _, _ => True) :
    conforms t (dispatch SIGNALS t r (call id nm))
      (V2.Signals.control .linux (request nm) (lookup (selected r (toStr id len))) (found t) (accept t)
        present) := by
  have actual := dispatchObserved t r id nm len nameLen room
  simp only [V2.Signals.control, observed] at actual ⊢
  dsimp only at accurate
  cases running : lookup (selected r (toStr id len)) <;>
    cases signal : requested .linux (request nm) <;>
    simp only [running, signal] at accurate actual ⊢
  all_goals first | exact actual | rw [← (fallback _ _ _ present (accept t)).mpr accurate]; exact actual

theorem routeWhen (t : signals.os.Trace) (pgid : Std.U32) (path : Str) (sig : Std.I32)
    (present : Bool) :
    let calls := attempts sig.val pgid.val (holders t path) present
    signals.signal t pgid path sig = ok (calls.any (accept t), record t calls) ↔
      (group sig.val pgid.val).any (accept t) = present ∨ individual sig.val (holders t path) = [] := by
  intro calls
  rw [route, ← fallback]
  constructor
  · intro h
    have effects := congrArg (fun out => out.2.calls) (ok_injective h)
    simp only [record, List.append_cancel_left_eq] at effects
    have injective : Function.Injective pending := by
      rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [pending]
    exact List.map_injective_iff.mpr injective effects
  · intro eq
    rw [eq]

def withFiles (t : signals.os.Trace) (out : Output) : signals.os.Trace := { t with holders := fun _ => out }

private theorem selectedRoute (t : signals.os.Trace) (pgid : Std.U32) (path : Str) (sig : Std.I32)
    (pids : Vec Std.I32) (pick : Std.I32 → Bool) (list : Result Output)
    (h : ∃ out, list = ok out ∧ out.val = selectHolders cast pick pids.val) :
    let targets := (selectHolders cast pick pids.val).map (·.val)
    let calls := onFailure sig.val pgid.val targets (accept t)
    ∃ out, list = ok out ∧ signals.signal (withFiles t out) pgid path sig =
      ok (calls.any (accept t), record (withFiles t out) calls) := by
  obtain ⟨out, run, eq⟩ := h
  have r := route (withFiles t out) pgid path sig
  simp only [holders, withFiles, eq] at r
  exact ⟨out, run, r⟩

theorem linuxRoute (t : signals.os.Trace) (pgid : Std.U32) (path : Str) (sig : Std.I32)
    (proc : signals.os.Proc) (v : signals.os.View) (b : (entries proc).length ≤ Std.Usize.max) :
    ∃ pids, linux_pids proc = ok pids ∧
      pids.val.map (·.val) = fromProc ((entries proc).map directoryRow) ∧
      let selected := selectHolders cast (fun p => linuxHolder (signals.os.bytes path) (files v p)) pids.val
      let calls := onFailure sig.val pgid.val (selected.map (·.val)) (accept t)
      ∃ out, linux_holders v pids path = ok out ∧
        signals.signal (withFiles t out) pgid path sig =
          ok (calls.any (accept t), record (withFiles t out) calls) := by
  obtain ⟨pids, run, values⟩ := linuxPids proc b
  exact ⟨pids, run, values, selectedRoute t pgid path sig pids _ _ (linuxHolders v pids path)⟩

theorem darwinRoute (t : signals.os.Trace) (pgid : Std.U32) (path : Str) (sig : Std.I32)
    (v : signals.os.View) (vnode : Std.U32) (len n got : Std.I32) (buffer : Vec Std.I32) :
    ∃ pids, darwin_pids n buffer got = ok pids ∧
      pids.val.map (·.val) = listed n.val got.val (buffer.val.map (·.val)) ∧
      let selected := selectHolders cast (vnodeFiles v path vnode len) pids.val
      let calls := onFailure sig.val pgid.val (selected.map (·.val)) (accept t)
      ∃ out, darwin_holders v pids path vnode len = ok out ∧
        signals.signal (withFiles t out) pgid path sig =
          ok (calls.any (accept t), record (withFiles t out) calls) := by
  obtain ⟨pids, run, values⟩ := darwinPids n got buffer
  exact ⟨pids, run, values, selectedRoute t pgid path sig pids _ _
    (darwinHolders v pids path vnode len)⟩

namespace Example

def running (stream : entry.stream.Stream) : signals.os.Registry :=
  ⟨⟨fun key => if signals.os.bytes key == bytes "s" then some (.Standalone 7#u64) else none⟩,
    fun _ => ⟨{ Life.session stream none with id := "s" }, 71#u32, "/dev/pts/3"⟩⟩

def fallback : signals.os.Trace :=
  ⟨fun path => if signals.os.bytes path == bytes "/dev/pts/3" then
      .from [99#u32] (by simp; scalar_tac) else .new _,
    .new _, fun _ => 0#i32, fun _ => none,
    fun a => !a.group && a.pid == 99 && a.signal == 1, []⟩

theorem holderAccepted (stream : entry.stream.Stream) :
    dispatch SIGNALS fallback (running stream) (.End "s") =
      ok (.Ok (), record fallback [⟨.group 71, 1⟩, ⟨.process 99, 1⟩]) := by
  have len : "s".toByteArray.size ≤ Std.U32.max := by change 1 ≤ Std.U32.max; scalar_tac
  have path : "/dev/pts/3".toByteArray.size ≤ Std.U32.max := by change 10 ≤ Std.U32.max; scalar_tac
  have site : selected (running stream) (toStr "s" len) =
      some (⟨true, none, .keep, false⟩, ⟨71, "/dev/pts/3"⟩) := by
    simp [selected, observe, running, raw, Life.slot, V2.Lifecycle.get, Except.toOption]
    rfl
  have room : fits (selected (running stream) (toStr "s" len)) := by
    rw [site]
    intro tty live
    have eq : Except.ok (ε := V2.ErrorCode) (Terminal.mk 71 "/dev/pts/3") = .ok tty := live
    cases eq
    exact path
  have matchGroup := dispatches fallback (running stream) "s" none len (by simp) room false
  rw [site] at matchGroup
  have proof := matchGroup (by left; rfl)
  have pids : found fallback "/dev/pts/3" = [99] := by
    simp [found, fallback, holders, raw]
    exact path
  change conforms fallback _ (answer (attempts 1 71 (found fallback "/dev/pts/3") false) (accept fallback)) at proof
  rw [pids] at proof
  change conforms fallback _ ⟨none, [⟨.group 71, 1⟩, ⟨.process 99, 1⟩]⟩ at proof
  obtain ⟨_ | _, result, good⟩ := proof
  · exact result
  · simp at good

end Example
end SignalProof

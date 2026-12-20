import ChildProof
import Shutdown

open Aeneas Aeneas.Std Result V2.Signals signals

namespace SignalProof

def closed (t : signals.os.Trace) (s : shutdown.Session)
    (path : Std.U64 → Str) (pgid : Std.U64 → Std.U32) := do
  let (reason, effect) ← shutdown.ending s
  match effect with
  | none => ok (reason, t)
  | some (p, slave, kind) =>
    let sig ← match kind with
      | .HUP => rustix.signal.Signal.HUP
      | .TERM => rustix.signal.Signal.TERM
      | .KILL => rustix.signal.Signal.KILL
    let (_, after) ← signals.signal t (pgid p) (path slave) sig
    ok (reason, after)

theorem hangup (t : signals.os.Trace) (s : shutdown.Session)
    (path : Std.U64 → Str) (pgid : Std.U64 → Std.U32) :
    let calls := onFailure 1 (pgid s.pgid).val (holders t (path s.slave)) (accept t)
    closed t s path pgid = ok (.Stopping,
      if (Life.terminal s.session).running then record t calls else t) := by
  intro calls
  cases live : (Life.terminal s.session).running <;>
    simp [closed, ShutdownCheck.notices, live, rustix.signal.Signal.HUP, route, calls]

open OutputLog V2.OutputLog drain in
theorem completed (child : signals.os.Child) (pid : Std.U32) (seen : child.id = some pid)
    (valid : validPid pid.val = true) (first : signals.First)
    (dir : marker.env.Path) (id : Str) (ps : List Poll) (terminal : Option Std.U64)
    (flushed : Bool) (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (terminal.map UScalar.val) true flushed (V2.OutputLog.start true) ps = some e) :
    let plan := V2.Signals.supervise pid.val (firstEvent first) (within child) (encodeReap child.after)
    let exit := result .linux plan.2
    ∃ p r next code c trace calls,
      _root_.child.leader child.id = ok p ∧ p.val = pid.val ∧
      signals.supervise child p first = ok (r, next) ∧
      next.actions.map action = child.actions.map action ++ plan.1 ∧
      signals.resolve converter r () = ok code ∧ exitValue code = exit ∧
      drain.managed (screen terminal) ⟨ps, flushed, false, []⟩ empty
          (ChildProof.childResult r code) () () ⟨some dir, []⟩ id =
        ok (trace, joined (initial terminal) terminal, calls) ∧
      value c = completion e exit ∧ trace.events = e.effects ∧
      calls.calls.map OutputLog.call =
        V2.OutputLog.managed id (terminal.map UScalar.val) e exit (publication dir id c) ∧
      ∀ leader sig, .command leader sig ∈ plan.1 →
        ∃ a b : Std.I32, a.val = leader ∧ b.val = sig ∧
          ∀ t : signals.os.Trace, (∀ pid ∈ t.pids.val, 0 ≤ pid.val) →
            signal_command t a b = ok (record t
              ((groups leader (t.pids.val.map (processRow t))).map (sendGroup sig))) := by
  obtain ⟨p, chosen, same⟩ := ChildProof.leader pid valid
  rw [← seen] at chosen
  intro plan exit
  obtain ⟨r, next, code, step, converted, actions, _, status⟩ := supervisor child p first
  rw [same] at actions status
  let handed := ChildProof.childResult r code
  have actual : Follow.status handed.supervised = exit := by cases code <;> exact status
  obtain ⟨c, trace, calls, _, result, events, store, visible⟩ :=
    OutputLog.managed dir id ps terminal flushed handed e room run
  rw [actual] at result visible
  refine ⟨p, r, next, code, c, trace, calls, chosen, same, step, actions, converted, status, store,
    result, events, visible, ?_⟩
  intro leader sig issued
  have sent : Action.command leader sig ∈ next.actions.map action := by
    rw [actions]
    exact List.mem_append_right _ issued
  obtain ⟨actual, _, eq⟩ := List.mem_map.mp sent
  cases actual <;> simp [action] at eq
  rename_i a b _
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨a, b, rfl, rfl, fun t valid => command t a b valid⟩

end SignalProof

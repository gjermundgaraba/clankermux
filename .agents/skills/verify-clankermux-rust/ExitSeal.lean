import Sealed.Funs
import ExitSnapshot
import V2.Summary

open Aeneas Aeneas.Std Result sealed

namespace ExitSeal

def status (s : Session) : V2.Status :=
  V2.Status.ofObservation (match s.body with | .Live _ => true | .Parked _ => false) s.exited_at

def policy : sealed.proto.message.OnExit → V2.OnExit
  | .Keep => .keep
  | .Remove => .remove

def exit : sealed.proto.message.Exit → V2.Exit
  | .Code n => .code n.val
  | .Signal sig => .signal sig

def coords : SealedBody → V2.Cursor
  | .Live l => ⟨l.stream.bytes.val, l.stream.markers.val⟩
  | .Parked p => ⟨p.offset.val, p.marker.val⟩

def fields (s : Session) :=
  (s.id, status s, s.exit.map exit, s.exited_at, policy s.on_exit, coords s.body)

theorem observed (s : Session) :
    ∃ now at', s.status = ok now ∧ s.cursor = ok at' ∧
      (match now with | .Running => V2.Status.running | .Restored => .restored | .Exited => .exited) = status s ∧
      (⟨at'.offset.val, at'.marker.val⟩ : V2.Cursor) = coords s.body := by
  cases b : s.body <;> cases e : s.exited_at <;>
    simp [Session.status, Session.cursor, Stream.offset, Stream.latest_seq, b, e, status, coords,
      V2.Status.ofObservation]

theorem inactive (s : Session) (stopped : status s ≠ .running) :
    ∃ why, s.running = ok (.Err (.NotRunning, why)) := by
  cases b : s.body <;> cases e : s.exited_at <;>
    simp_all [status, V2.Status.ofObservation, Session.running, core.convert.IntoFrom.into,
      _root_.alloc.string.String.Insts.CoreConvertFromShared0Str.from]

inductive Step : Session → Session → Prop
  | idle (s) : Step s s
  | label {s t p} (call : sealed.label s p = ok t) : Step s t
  | ack {s t ids reply} (call : s.ack ids = ok (reply, t)) : Step s t
  | attach {s t id request} (rows) (call : sealed.open {s with attached := rows} id request = ok t) : Step s t
  | detach {s t id} (call : s.remove_attachment id = ok t) : Step s t
  | resize {s t p reply} (call : sealed.resize s p = ok (reply, t)) : Step s t
  | submit {s t id report} (call : sealed.submit s id report = ok t) : Step s t
  | claim {s t id v changed} (call : sealed.claim s id v = ok (changed, t)) : Step s t
  | timer {s t changed} (call : sealed.timer s = ok (changed, t)) : Step s t

private theorem report (s : Session) (stopped : status s ≠ .running) (v source) {changed t}
    (call : s.apply_report v source = ok (changed, t)) : fields t = fields s := by
  rcases s with ⟨id, label, policy, stamp, code, rows, size, owner, records, events, viewers, body⟩
  cases body <;> cases stamp <;>
    simp_all [status, V2.Status.ofObservation, Session.apply_report]
  · rename_i live _
    cases h : live.pending <;>
      simp [h, core.option.Option.is_some_and,
        Session.apply_report.closure.Insts.CoreOpsFunctionFnOnceTuplePendingBool.call_once] at call <;>
      (obtain ⟨_, rfl⟩ := call; rfl)

theorem frame {s t} (step : Step s t) (stopped : status s ≠ .running) : fields t = fields s := by
  cases step with
  | idle => rfl
  | label call => cases ok_injective call; rfl
  | ack call =>
    unfold Session.ack at call
    obtain ⟨⟨rows, records⟩, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    simp only [Session.announce, bind_ok] at call
    cases ok_injective call
    rfl
  | attach rows call =>
    obtain ⟨_, no⟩ := inactive {s with attached := rows} stopped
    unfold sealed.open at call
    split at call
    · cases ok_injective call; rfl
    · simp [no, core.result.Result.is_ok] at call
      cases call; rfl
  | detach call =>
    unfold Session.remove_attachment at call
    obtain ⟨rows, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨owner, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, no⟩ := inactive {s with attached := rows, size_owner := owner} stopped
    split at call
    · simp [no, core.result.Result.is_ok] at call
      cases call; rfl
    · cases ok_injective call; rfl
  | resize call =>
    obtain ⟨_, no⟩ := inactive s stopped
    unfold sealed.resize at call
    simp [no, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    rw [call.2]
  | submit call =>
    unfold sealed.submit Session.record_viewport Session.live_mut at call
    cases b : s.body with
    | Parked => simp [b] at call; cases call; simp [fields, status, coords, b]
    | Live l =>
      simp [b] at call
      obtain ⟨next, run, call⟩ := success.mp call
      have kept : next.stream = l.stream := by
        unfold sealed.queue at run
        cases old : l.pending <;> simp only [old, core.option.Option.take] at run
        · cases ok_injective run; rfl
        · obtain ⟨_, _, run⟩ := success.mp run
          obtain ⟨_, _, run⟩ := success.mp run
          obtain ⟨_, _, run⟩ := success.mp run
          split at run <;> (cases ok_injective run; rfl)
      cases ok_injective call
      simp [fields, status, coords, b, kept]
  | claim call =>
    simp only [sealed.claim, Session.record_viewport, bind_ok] at call
    obtain ⟨⟨changed, next⟩, run, call⟩ := success.mp call
    have same := report _ (by exact stopped) _ _ run
    cases changed <;> (cases ok_injective call; exact same)
  | timer call =>
    unfold sealed.timer Session.live_mut wake tick at call
    cases b : s.body with
    | Parked => simp [b] at call; obtain ⟨_, rfl⟩ := call; rfl
    | Live l =>
      simp [b] at call
      let ready := {s with body := .Live {l with pending := none, timer_running := false}}
      have same : fields ready = fields s := by simp [ready, fields, status, coords, b]
      have quiet : status ready ≠ .running := by simpa [ready, status, b] using stopped
      split at call
      · cases ok_injective call; exact same
      · obtain ⟨⟨changed, u⟩, run, call⟩ := success.mp call
        have kept := (report ready quiet _ _ run).trans same
        cases changed <;> (cases ok_injective call; exact kept)

theorem history (states : Nat → Session) {finish last : Nat}
    (steps : ∀ i, finish ≤ i → i < last → Step (states i) (states (i + 1)))
    (stopped : status (states finish) ≠ .running) :
    ∀ i, finish ≤ i → i ≤ last → fields (states i) = fields (states finish) := by
  intro i lower
  induction i, lower using Nat.le_induction with
  | base => intro _; rfl
  | succ i lower ih =>
    intro upper
    have same := ih (by omega)
    have still : status (states i) = status (states finish) := congrArg (·.2.1) same
    exact (frame (steps i lower (by omega)) (still ▸ stopped)).trans same

theorem captured {s : lifecycle.Session} {e stamp bytes markers t}
    (payload : ExitSnapshot.Payload s e stamp bytes markers t) :
    V2.Summary.finalFields (Pages.project t) =
      (s.id, .exited, some (Life.exit e), some stamp, (Life.terminal s).onExit, ⟨bytes, markers⟩) := by
  simp [V2.Summary.finalFields, Pages.project, payload.id, payload.status, payload.value, payload.stamp,
    payload.policy, payload.offset, payload.marker, Pages.status]

end ExitSeal

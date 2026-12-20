import Carrier

open Aeneas Aeneas.Std Result
open V2.Carrier

namespace Carrier

theorem tcp {T : Type} (accepted : T) (registry : gate.Registry) :
    ∃ time permissions c,
      gate.tcp_access accepted = ok (time, permissions) ∧ time = accepted ∧ permissions = .Control ∧
      gate.Connection.start permissions registry = ok c ∧ Rendezvous.stage c = .awaiting ∧
      c.access = permissions := by
  obtain ⟨c, start, fresh, access, _⟩ := Rendezvous.initial .Control registry
  exact ⟨_, _, _, rfl, rfl, rfl, start, fresh, access⟩

def authorization (allowed : Option V2.Authority) (body : Option String) :
    core.result.Result gate.Access (Option String) :=
  match allowed with
  | none => .Err body
  | some a => .Ok (access a)

theorem denied {R : Type} (response : R) (body : Option String) :
    gate.callback (authorization none body) response none =
      ok (.Err ⟨.FORBIDDEN, body⟩, none) := by
  simp [gate.callback, authorization, core.result.Result.map_err,
    gate.callback.closure.Insts.CoreOpsFunctionFnOnceTupleOptionStringErrorResponse.call_once,
    gate.ErrorResponse.new, gate.ErrorResponse.status_mut,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def timely {S : Type} (onTime : Bool) (outcome : core.result.Result (S × gate.Access) Unit) :
    core.result.Result (core.result.Result (S × gate.Access) Unit) Unit :=
  if onTime then .Ok outcome else .Err ()

def served {S T : Type} (onTime : Bool) (ws : S) (accepted : T) (a : gate.Access) :=
  if onTime then some (ws, accepted, a) else none

theorem upgraded {R S T : Type} (response : R) (ws : S) (accepted : T)
    (onTime : Bool) (permission : gate.Access) :
    ∃ granted outcome,
      gate.callback (.Ok permission) response none = ok (.Ok response, granted) ∧
      granted = some permission ∧ gate.finish_upgrade granted ws = ok outcome ∧
      outcome = .Ok (ws, permission) ∧
      gate.browser_ready (timely onTime outcome) accepted = ok (served onTime ws accepted permission) ∧
      gate.proxy_ready (timely onTime outcome) accepted = ok (served onTime ws accepted permission) := by
  refine ⟨some permission, .Ok (ws, permission), ?_, rfl, ?_, rfl, ?_⟩
  · simp [gate.callback, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  · simp [gate.finish_upgrade, core.option.Option.expect]
  · cases onTime <;> exact upgrade _ _

theorem started {S : Type} (ws : S) (accepted : Nat) (onTime : Bool) (permission : gate.Access)
    (registry : gate.Registry) (servedNow : served onTime ws accepted permission ≠ none) :
    ∃ time granted c ms,
      served onTime ws accepted permission = some (ws, time, granted) ∧
      gate.socket_access time granted = ok (accepted, permission) ∧
      gate.Connection.start granted registry = ok c ∧ c.access = permission ∧
      gate.upgrade_timeout registry.config.limits = ok ms ∧
      gate.Connection.deadline c c.registry.config.limits = ok (ms, true) ∧
      V2.Connection.deadline time (Rendezvous.limits c.registry.config.limits) (Rendezvous.stage c) =
        some (accepted + ms / 1000000) := by
  simp [served] at servedNow
  obtain ⟨c, start, fresh, stored, same, _⟩ := Rendezvous.initial permission registry
  obtain ⟨ms, active, actual, deadline⟩ := Rendezvous.deadline c accepted
  rw [fresh] at deadline
  have running : active = true := by
    cases active
    · simp [V2.Connection.deadline] at deadline
    · rfl
  subst active
  refine ⟨accepted, permission, c, ms, by simp [served, servedNow], rfl, start, stored, ?_,
    actual, by rw [fresh]; exact deadline.symm⟩
  rw [← same]
  cases h : c.hello with
  | none =>
    simp [gate.Connection.deadline, h, core.option.Option.is_none, core.time.Duration.from_millis] at actual
    simp [gate.upgrade_timeout, core.time.Duration.from_millis, actual]
  | some _ => simp [Rendezvous.stage, h] at fresh

end Carrier

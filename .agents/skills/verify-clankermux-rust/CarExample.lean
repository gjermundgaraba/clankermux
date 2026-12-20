import Carrier

open Aeneas Aeneas.Std Result V2.Carrier

namespace Carrier.Example

def session := "3f42c980-8cae-4451-abe5-712c1d32bdec"
def value := "watch:" ++ session

theorem shape : parts value = some ("watch", session) ∧ uuid session ∧
    proxy [some value] = some (.watch (some session)) := by
  have split : parts value = some ("watch", session) := by decide +kernel
  have valid : uuid session := by decide +kernel
  exact ⟨split, valid, by simp [proxy, parse, split, valid, mode]⟩

open Rendezvous

theorem sessionBound : session.toByteArray.size ≤ Std.U32.max := by
  simp [session, U32.max_eq]; decide +kernel

theorem valueBound : value.toByteArray.size ≤ Std.U32.max := by
  simp [value, session, U32.max_eq]; decide +kernel

theorem modeBound : "watch".toByteArray.size ≤ Std.U32.max := by
  simp [U32.max_eq]; decide +kernel

def openRequest : gate.proto.message.Open := ⟨session, false, none, none, none⟩

theorem watch :
    ∃ limits c w next,
      gate.proxy (some (.Ok (toStr value valueBound))) none (some (toStr "watch" modeBound, toStr session sessionBound))
        (.Ok session) = ok (.Ok (.Watch (some session))) ∧
      _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok limits ∧
      gate.Connection.start (.Watch (some session)) ⟨⟨"2", fromWire limits⟩, "a"⟩ = ok c ∧
      gate.Connection.impl.hello c (rawInput (some Rendezvous.Example.hi))
        (.Ok Rendezvous.Example.peer) (toStr "vt") = ok (.Ok (.Welcome, 0#u32, w), next) ∧
      "session-scoped" ∈ (project w).capabilities ∧
      next.open_access (1#u32) openRequest = ok (.Ok {openRequest with read_only := true}) ∧
      next.admit Rendezvous.Example.request = ok (.Err (7#i64, .ReadOnly)) := by
  obtain ⟨split, valid, granted⟩ := shape
  obtain ⟨limits, c, w, next, grant, defaults, start, _, _, greeted, present, authority,
      admit⟩ := scopedWelcome value "watch" session valueBound modeBound sessionBound split (.Ok session)
      (by simp [valid]) (by intro s h; cases h; exact sessionBound) _ granted "2" "a" "vt"
      (by simp [U32.max_eq]; decide +kernel) Rendezvous.Example.peer rfl
  have scope : Admission.small (Admission.authority next.access).scope := by
    rw [authority]; simpa [Admission.small, V2.Authority.scope] using sessionBound
  refine ⟨_, _, _, _, grant, defaults, start, greeted, present, ?_, ?_⟩
  · obtain ⟨out, raw, result⟩ := Admission.opening next (1#u32) openRequest scope
    rw [authority] at result
    cases out with
    | Err fail =>
      simp [openRequest, V2.Access.openDecision, V2.Authority.scope] at result
    | Ok actual =>
      simp [openRequest, V2.Access.openDecision, V2.Authority.scope] at result
      rw [raw, result.1, ← result.2]
      rfl
  · have small : Admission.bounded next Rendezvous.Example.request := by
      refine ⟨by simp [Rendezvous.Example.request, U32.max_eq]; decide +kernel, scope, ?_⟩
      change Admission.small (Admission.sessionField (observe (.obj [])))
      simp [observe, Admission.sessionField, Admission.small]
    obtain ⟨out, raw, _, result⟩ := admit _ small
    rw [raw]
    change Admission.decision out = .reject 7 .readOnly at result
    rcases out with (_ | ⟨id, e⟩)
    · contradiction
    · simp [Admission.decision] at result
      have eq : id = 7#i64 := IScalar.eq_of_val_eq result.1
      rw [eq]
      cases e <;> simp_all [Admission.error]

end Carrier.Example

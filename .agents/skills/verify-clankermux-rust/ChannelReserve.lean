import ChannelRows
import OpenProof

open Aeneas Aeneas.Std Result gate
open OpenProof V2.Opening

namespace Slots

def delivered : core.result.Result Unit Unit → Bool
  | .Ok _ => true
  | .Err _ => false

def commit (before : Connection) (ch : Std.U32) (h : Option Handle)
    (r : entry.opening.Attempt) (joined : Bool) (after : Connection) : V2.Channels.Result → Prop
  | .joining => r.joined ∧ ¬joined ∧ after = before
  | .vacant => r.proceed ∧ (r.joined → joined) ∧ before.collect = ok after
  | .collision .endPrevious =>
    ¬r.proceed ∧ r.ended = some .ChannelInUse ∧ r.error = none ∧
    ∃ p prev, r.restored = some (ch, p) ∧ h = some prev ∧ before.restore ch prev = ok after
  | .collision .directError =>
    ¬r.proceed ∧ r.ended = some .ChannelInUse ∧ r.error = some (ch, .ChannelInUse) ∧
    r.restored = none ∧ after = before

theorem reserve (c : Connection) (ch : Std.U32) (sent : core.result.Result Unit Unit) (joined : Bool) :
    let step := V2.Channels.beginStep (view c) ch.bv (delivered sent) joined
    ∃ h rest p r, c.withdraw ch = ok (h, rest) ∧
      prior h sent = ok p ∧ attempt.reserve ch p = ok r ∧
      ∃ next, commit rest ch h r joined next step.1 ∧ view next = step.2 := by
  intro step
  obtain ⟨h, rest, removed, same, rows, gone⟩ := removed c ch
  obtain ⟨p, read, call⟩ := channel h ch sent
  refine ⟨h, rest, p, _, removed, read, call, ?_⟩
  unfold step V2.Channels.beginStep
  rw [← same, ← rows]
  cases h with
  | none =>
    exact ⟨_, ⟨rfl, by intro bad; exact False.elim (Bool.false_ne_true bad), collect rest⟩, retained rest⟩
  | some h =>
    simp only [prior, Admission.state, bind_ok] at read
    have peq := ok_injective read
    subst p
    simp only [Option.map_some, slot, Admission.handle]
    by_cases finish : (h.task || h.ended) = true
    · rw [ite_eq_left finish, ite_eq_left finish]
      cases joined
      · exact ⟨rest, ⟨rfl, by simp, rfl⟩, rfl⟩
      · exact ⟨_, ⟨rfl, by simp, collect rest⟩, retained rest⟩
    · rw [ite_eq_right finish, ite_eq_right finish]
      cases sent with
      | Err _ => exact ⟨rest, ⟨Bool.false_ne_true, rfl, rfl, rfl, rfl⟩, rfl⟩
      | Ok _ => exact ⟨_, ⟨Bool.false_ne_true, rfl, rfl, _, h, rfl, rfl, (put rest ch h).1⟩, used rest ch h⟩

end Slots

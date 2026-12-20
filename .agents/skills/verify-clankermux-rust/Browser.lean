import Joined

open Aeneas Aeneas.Std Result
open V2.Carrier

namespace Carrier.Example

def page := "HTTPS://APP:443/"

private theorem textBytes : page.toByteArray.size ≤ Std.U32.max := by simp [U32.max_eq, page]; decide +kernel
private theorem schemeBytes : (fields page).scheme.toByteArray.size ≤ Std.U32.max := by
  simp [U32.max_eq]; decide +kernel
private theorem authorityBytes : (fields page).authority.toByteArray.size ≤ Std.U32.max := by
  simp [U32.max_eq]; decide +kernel

def split : Option (Str × Str) :=
  some (toStr "app", toStr "443")

theorem tlsBrowser (registry : gate.Registry) (accepted socket : Nat) :
    let f := fields page
    ∃ out allowed refused grant outcome instant permission c ms,
      gate.normalized (toStr page textBytes) f.scheme.isEmpty f.legal f.authority.isEmpty f.forbidden
        (toStr f.scheme schemeBytes) (toStr f.authority authorityBytes) f.bracket split = ok out ∧
      (let text := (observed out).map (display ∘ readOrigin)
       text = some "https://app" ∧
       gate.origin text (text.any (["https://app"].contains ·)) = ok allowed ∧
       gate.origin text (text.any (([] : List String).contains ·)) = ok refused) ∧
      gate.callback (review refused) () none = ok (.Err ⟨.FORBIDDEN, some "origin not allowed"⟩, none) ∧
      gate.callback (review allowed) () none = ok (.Ok (), grant) ∧ grant = some .Control ∧
      gate.finish_upgrade grant socket = ok outcome ∧
      gate.browser_ready (timely false outcome) accepted = ok none ∧
      gate.browser_ready (timely true outcome) accepted = ok (some (socket, instant, permission)) ∧
      gate.socket_access instant permission = ok (accepted, .Control) ∧
      gate.Connection.start permission registry = ok c ∧ c.access = .Control ∧
      gate.upgrade_timeout registry.config.limits = ok ms ∧
      gate.Connection.deadline c c.registry.config.limits = ok (ms, true) ∧
      V2.Connection.deadline instant (Rendezvous.limits c.registry.config.limits) (Rendezvous.stage c) =
        some (accepted + ms / 1000000) := by
  intro f
  have right : split.map (fun (label, p) => (owned label, owned p)) = suffix (fields page).authority := by
    simp only [split, Option.map_some, decoded]
    decide +kernel
  obtain ⟨out, allowed, raw, meaning, origin, yes⟩ :=
    Carrier.authorize ["https://app"] page textBytes schemeBytes authorityBytes split right
  let text := (observed out).map (display ∘ readOrigin)
  have rendered : text = some "https://app" := by
    unfold text
    rw [← Option.map_map, meaning]
    decide +kernel
  obtain ⟨refused, no, rejected⟩ := browserResponse [] text ()
  rw [empty] at rejected
  rw [show V2.Carrier.authorize ["https://app"] (some page) = some .control from originCases.1] at yes
  obtain ⟨grant, outcome, call, role, upgraded, success, handed, _⟩ :=
    Carrier.upgraded () socket accepted true .Control
  obtain ⟨time, permission, c, ms, delivered, opened, started, perm, budget, shared, timer⟩ :=
    Carrier.started socket accepted true .Control registry (by simp [served])
  rw [delivered] at handed
  refine ⟨_, _, _, _, _, _, _, _, _, raw, ⟨rendered, origin, no⟩, rejected, ?_, role, upgraded, ?_, handed,
    opened, started, perm, budget, shared, timer⟩
  · rw [yes]; exact call
  · rw [success]; exact (upgrade _ _).1

end Carrier.Example

import Origin
import CarExample

open Aeneas Aeneas.Std Result
open V2.Carrier

namespace Carrier

def trust : core.result.Result gate.Access Unit → core.result.Result gate.Access (Option String)
  | .Ok a => .Ok a
  | .Err _ => .Err none

def handshake (response : Unit) (permissions : Option V2.Authority) :
    core.result.Result Unit gate.ErrorResponse × Option gate.Access :=
  match permissions with
  | some a => (.Ok response, some (access a))
  | none => (.Err ⟨.FORBIDDEN, none⟩, none)

theorem trusted (response : Unit) (permissions : Option V2.Authority) :
    gate.callback (trust (decision permissions)) response none = ok (handshake response permissions) := by
  cases permissions with
  | none => exact denied _ _
  | some a =>
    obtain ⟨_, _, called, grant, _⟩ := upgraded response () () true (access a)
    rw [grant] at called
    exact called

def incoming (first : Option (core.result.Result Str Unit)) (second : Option Unit)
    (split : Option (Str × Str)) (parsed : core.result.Result String Unit)
    (permissions : Option V2.Authority) : Prop :=
  ∃ selected,
    gate.proxy first second split parsed = ok selected ∧ selected = decision permissions ∧
    gate.callback (trust selected) () none = ok (handshake () permissions)

theorem duplicates (first : Option (core.result.Result Str Unit)) (split : Option (Str × Str))
    (parsed : core.result.Result String Unit) :
    incoming first (some ()) split parsed none :=
  ⟨_, more first split parsed, rfl, trusted () none⟩

theorem absent (split : Option (Str × Str)) (parsed : core.result.Result String Unit) :
    incoming none none split parsed none ∧ incoming (some (.Err ())) none split parsed none :=
  ⟨⟨_, (noValue split parsed).1, rfl, trusted () none⟩,
    ⟨_, (noValue split parsed).2, rfl, trusted () none⟩⟩

theorem scope (v word id : String)
    (hv : v.toByteArray.size ≤ Std.U32.max) (hw : word.toByteArray.size ≤ Std.U32.max)
    (hi : id.toByteArray.size ≤ Std.U32.max) (split : parts v = some (word,id))
    (parsed : core.result.Result String Unit) (canonical : parsed = .Ok id ↔ uuid id)
    (small : ∀ normalized, parsed = .Ok normalized → normalized.toByteArray.size ≤ Std.U32.max) :
    incoming (some (.Ok (toStr v hv))) none (some (toStr word hw, toStr id hi)) parsed (proxy [some v]) :=
  ⟨_, pair v word id hv hw hi split parsed canonical small, rfl, trusted _ _⟩

theorem allSessions (v : String) (hv : v.toByteArray.size ≤ Std.U32.max)
    (plain : parts v = none) (parsed : core.result.Result String Unit) :
    incoming (some (.Ok (toStr v hv))) none none parsed (proxy [some v]) :=
  ⟨_, one v hv parsed plain, rfl, trusted _ _⟩

namespace Example

theorem admission (t : Nat) (onTime : Bool) (ws : Nat) :
    ∃ (hv : value.toByteArray.size ≤ Std.U32.max)
      (hm : "watch".toByteArray.size ≤ Std.U32.max)
      (hs : session.toByteArray.size ≤ Std.U32.max), ∃ permissions grant accepted,
      gate.proxy (some (.Ok (toStr value hv))) none (some (toStr "watch" hm, toStr session hs))
        (.Ok session) = ok (.Ok permissions) ∧
      gate.callback (.Ok permissions) () none = ok (.Ok (), grant) ∧ grant = some permissions ∧
      gate.finish_upgrade grant ws = ok accepted ∧
      gate.proxy_ready (timely onTime accepted) t =
        ok (if onTime then some (ws, t, .Watch (some session)) else none) := by
  obtain ⟨_, _, _, _, authorized, _⟩ := watch
  obtain ⟨g, out, callback, tokens, finish, _, _, done⟩ :=
    upgraded () ws t onTime (.Watch (some session))
  exact ⟨valueBound, modeBound, sessionBound, _, g, out, authorized, callback, tokens, finish, done⟩

theorem originCases :
    V2.Carrier.authorize ["https://app"] (some "HTTPS://APP:443/") = some .control ∧
    V2.Carrier.authorize ["http://[::1]:6000"] (some "HTTP://[::1]:6000/") = some .control ∧
    V2.Carrier.authorize ["null"] (some "null") = some .control ∧
    V2.Carrier.authorize ["http://app"] (some "http://app/path") = none ∧
    V2.Carrier.authorize ["https://app"] (some "https://app:0") = none := by
  decide +kernel

end Example

end Carrier

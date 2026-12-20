import Upgrade
import V2.Origin

open Aeneas Aeneas.Std Result
open V2.Carrier

namespace Carrier

def readOrigin : Origin Str → Origin String
  | .opaqueNull => .opaqueNull
  | .named s h p => .named (owned s) (owned h) p

private theorem fieldsRead (null empty legal absent forbidden : Bool) (s h : Str)
    (defaultPort : Option Nat) (bracket : Bool) (right : Option (Str × Str)) :
    (normalized null empty legal absent forbidden s h defaultPort bracket
      (right.map fun (label, p) => (label, V2.Carrier.port (owned p)))).map readOrigin =
      normalized null empty legal absent forbidden (owned s) (owned h) defaultPort bracket
        (right.map fun (label, p) => (owned label, V2.Carrier.port (owned p))) := by
  unfold normalized
  split
  · rfl
  split
  · rfl
  rcases right with (_|⟨host, raw⟩)
  · rfl
  cases bracket <;> simp only [Option.map_some] <;> cases V2.Carrier.port (owned raw) <;> rfl

theorem authorize (allow : List String) (text : String)
    (small : text.toByteArray.size ≤ Std.U32.max)
    (s : (fields text).scheme.toByteArray.size ≤ Std.U32.max)
    (h : (fields text).authority.toByteArray.size ≤ Std.U32.max)
    (right : Option (Str × Str))
    (host : (right.map fun (label, p) => (owned label, owned p)) = suffix (fields text).authority) :
    let f := fields text
    ∃ out judged,
      gate.normalized (toStr text small) f.scheme.isEmpty f.legal f.authority.isEmpty f.forbidden
        (toStr f.scheme s) (toStr f.authority h) f.bracket right = ok out ∧
      (observed out).map readOrigin = origin text ∧
      (let normalized := (observed out).map (display ∘ readOrigin)
       gate.origin normalized (normalized.any (allow.contains ·)) = ok judged) ∧
      judged = (match V2.Carrier.authorize allow (some text) with
        | some a => .Ok (access a)
        | none => .Err (some (toStr "origin not allowed"))) := by
  intro f
  obtain ⟨out, raw, exactOrigin⟩ := normalization f.scheme text s small f.scheme.isEmpty f.legal
    f.authority.isEmpty f.forbidden (toStr f.authority h) f.bracket right
  have exact : (observed out).map readOrigin = origin text := by
    rw [exactOrigin, fieldsRead, decoded, decoded]
    simp only [origin, hostPort, ← host, Option.map_map]
    rfl
  refine ⟨out, _, raw, exact, allowList _ _, ?_⟩
  rw [← Option.map_map, exact]
  rfl

def review (judged : core.result.Result gate.Access (Option Str)) :=
  match judged with
  | .Ok role => core.result.Result.Ok role
  | .Err body => core.result.Result.Err (body.map owned)

theorem browserResponse {R : Type} (allow : List String) (value : Option String) (response : R) :
    ∃ decision,
      gate.origin value (value.any (allow.contains ·)) = ok decision ∧
      gate.callback (review decision) response none =
        ok (match browser allow value with
          | some a => (.Ok response, some (access a))
          | none => (.Err ⟨.FORBIDDEN, some "origin not allowed"⟩, none)) := by
  refine ⟨_, allowList _ _, ?_⟩
  cases browser allow value with
  | some role =>
    obtain ⟨_, _, call, granted, _⟩ := upgraded response () () true (access role)
    rw [granted] at call
    exact call
  | none =>
    simp only [review, Option.map_some, decoded]
    exact denied response _

end Carrier

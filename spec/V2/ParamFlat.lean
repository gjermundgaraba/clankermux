import V2.Discovery
import V2.Param

namespace V2.Param

def slot {α : Type} (name : String) (read : Json → Option α) (fallback seen : Option α) (fs : Fields) :=
  let hits := fs.filterMap fun (key, j) => if key = name then some (read j) else none
  match seen.toList.map some ++ hits with
  | [] => fallback
  | [one] => one
  | _ => none

theorem take {α : Type} (name : String) (read : Json → Option α) (fallback seen : Option α)
    (k : String) (j : Json) (fs : Fields) :
    slot name read fallback seen ((k,j)::fs) =
      if k = name then
        if seen.isSome then none else (read j).bind (fun v => slot name read fallback (some v) fs)
      else slot name read fallback seen fs := by
  by_cases h : k = name
  · subst k
    cases seen <;> cases v : read j <;> simp [slot, v] <;>
      split <;> simp_all
  · simp [slot, h]

def restrict {α : Type} (names : List String) (fs : Fields) (value : Option α) :=
  match fs.all (fun p => decide (p.1 ∈ names)) with
  | true => value
  | false => none

theorem head {α : Type} (names : List String) (k : String) (j : Json) (fs : Fields) (v : Option α) :
    restrict names ((k,j)::fs) v = if k ∈ names then restrict names fs v else none := by
  by_cases h : k ∈ names <;> simp [restrict,h]

theorem invalid {α : Type} (names : List String) (fs : Fields) :
    restrict names fs (none : Option α) = none := by unfold restrict; split <;> rfl

def both {α β : Type} (x : Option α) (y : Option β) : Option (α × β) := do
  return (← x, ← y)

theorem absentLeft {α β : Type} (x : Option β) : both (none : Option α) x = none := rfl

theorem absent {α β : Type} (x : Option α) : both x (none : Option β) = none := by
  cases x <;> rfl

def bySession := single "session" none Json.string?

def listAfter := single "after" (some none) (maybe Json.string?)

def annotated (key : String) (fs : Fields) (s other : Option String) :=
  restrict ["session", key] fs (
    both (slot "session" Json.string? none s fs) (slot key Json.string? none other fs))

def subscription (fs : Fields) (a : Option (Option Nat)) (i : Option (Option String)) :=
  restrict ["after", "incarnation"] fs (
    both (slot "after" (maybe Json.u64?) (some none) a fs) (slot "incarnation" (maybe Json.string?) (some none) i fs))

def disconnection (fs : Fields) (s : Option String) (ch : Option Nat) (r : Option (Option String)) :=
  restrict ["session", "channel", "reason"] fs (
    both (slot "session" Json.string? none s fs)
      (both (slot "channel" Json.u64? none ch fs) (slot "reason" (maybe Json.string?) (some none) r fs)))

def progress (fs : Fields) (s : Option String) (a : Option Nat)
    (t m : Option (Option Nat)) :=
  restrict ["session", "after", "timeout_ms", "max_bytes"] fs (
    both (slot "session" Json.string? none s fs)
      (both (slot "after" Json.u64? none a fs)
        (both (slot "timeout_ms" (maybe Json.u64?) (some none) t fs)
          (slot "max_bytes" (maybe Json.u64?) (some none) m fs))))

inductive Flat where
  | target (session : String)
  | page (after : Option String)
  | annotation (data : String × String)
  | subscription (data : Option Nat × Option String)
  | detach (data : String × Nat × Option String)
  | follow (data : String × Nat × Option Nat × Option Nat)

def flatMethods : List Method :=
  [.stop, .inspect, .end, .remove, .list, .signal, .label, .subscribe, .detach, .follow]

def flat (m : Method) (fs : Fields) : Option Flat :=
  match m with
  | .stop | .inspect | .end | .remove => (bySession fs).map .target
  | .list => (listAfter fs).map .page
  | .signal => (annotated "signal" fs none none).map .annotation
  | .label => (annotated "label" fs none none).map .annotation
  | .subscribe => (subscription fs none none).map .subscription
  | .detach => (disconnection fs none none none).map .detach
  | .follow => (progress fs none none none none).map .follow
  | _ => none

theorem flatCoverage : flatMethods.Nodup ∧
    ∀ m : Method, m ∈ flatMethods ↔
      (match Payload.paramsShape m with
      | .named name _ => ["SessionParams", "ListParams", "SignalParams", "LabelParams",
          "SubscribeParams", "DetachParams", "FollowParams"].contains name
      | _ => false) = true := by
  refine ⟨by decide, ?_⟩
  intro m
  cases m <;> decide

end V2.Param

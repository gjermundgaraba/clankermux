import V2.Json

namespace V2.Param

abbrev Fields := List (String × Json)

def single {α : Type} (key : String) (empty : Option α) (get : Json → Option α) : Fields → Option α
  | [] => empty
  | [(k, j)] => if k = key then get j else none
  | _ => none

def cancel := single "id" none Json.i64?

def optional {α} (j : Json) (value : Option α) : Option (Option α) :=
  match j with
  | .null => some none
  | _ => value.map some

def maybe {α : Type} (read : Json → Option α) (j : Json) := optional j (read j)

def method := maybe Json.string?

def describe := single "method" (some none) method

theorem cancelTarget (xs : Fields) (target : Int) :
    cancel xs = some target ↔ xs = [("id", .int target)] ∧ -(2^63) ≤ target ∧ target < 2^63 := by
  match xs with
  | [] | _::_::_ => simp [cancel, single]
  | [(k, j)] =>
    by_cases h : k = "id"
    · subst k
      cases j <;> simp [cancel, single, Json.i64?] <;> omega
    · simp [cancel, single, h]

theorem describeAll (xs : Fields) :
    describe xs = some none ↔ xs = [] ∨ xs = [("method", .null)] := by
  match xs with
  | [] | _::_::_ => simp [describe, single]
  | [(k, j)] => cases j <;> simp [describe, single, method, maybe, optional, Json.string?]

theorem describeOne (xs : Fields) (s : String) :
    describe xs = some (some s) ↔ xs = [("method", .str s)] := by
  match xs with
  | [] | _::_::_ => simp [describe, single]
  | [(k, j)] => cases j <;> simp [describe, single, method, maybe, optional, Json.string?]

abbrev Window := String × Nat × Option Nat

private def values {α} (key : String) (read : Json → Option α) (xs : Fields) :=
  xs.filterMap fun (k,v) => if k = key then some (read v) else none

def complete (xs : Fields) (session : Option String) (offset : Option Nat)
    (limit : Option (Option Nat)) : Option Window :=
  if xs.all (fun p => p.1 == "session" || p.1 == "after" || p.1 == "max_bytes") then
    match session.toList.map some ++ values "session" Json.string? xs,
          offset.toList.map some ++ values "after" Json.u64? xs,
          limit.toList.map some ++ values "max_bytes" (fun j => optional j j.u64?) xs with
    | [some s], [some a], [] => some (s, a, none)
    | [some s], [some a], [some m] => some (s, a, m)
    | _, _, _ => none
  else none

def window (xs : Fields) : Option Window := complete xs none none none

theorem session (xs : Fields) (s a m) (j : Json) :
    complete (("session",j)::xs) s a m =
      if s.isSome then none else j.string?.bind fun t => complete xs (some t) a m := by
  cases s <;> cases h : j.string? <;>
    simp [complete, values, h] <;> first | rfl | apply ite_self

theorem after (xs : Fields) (s a m) (j : Json) :
    complete (("after",j)::xs) s a m =
      if a.isSome then none else j.u64?.bind fun i => complete xs s (some i) m := by
  cases a <;> cases h : j.u64? <;>
    simp [complete, values, h] <;> first | rfl | apply ite_self

theorem maximum (xs : Fields) (s a m) (j : Json) :
    complete (("max_bytes",j)::xs) s a m =
      if m.isSome then none else (optional j j.u64?).bind fun i => complete xs s a (some i) := by
  cases m <;> cases h : optional j j.u64? <;>
    simp [complete, values, h] <;> first | rfl | apply ite_self

theorem unknown (xs : Fields) (s a m) (k : String) (j : Json)
    (hs : k ≠ "session") (ha : k ≠ "after") (hm : k ≠ "max_bytes") :
    complete ((k,j)::xs) s a m = none := by
  simp [complete, hs, ha, hm]

theorem done (s a m) :
    complete [] s a m = (do pure (← s, ← a, m.getD none)) := by
  cases s <;> cases a <;> cases m <;> rfl

end V2.Param

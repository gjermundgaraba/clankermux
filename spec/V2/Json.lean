namespace V2

private def digits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

private def decimalMantissa (s : String) (exponent : Bool) : Bool :=
  let whole := fun t => digits t && (t == "0" || !t.startsWith "0")
  match (s.dropPrefix "-").copy.splitOn "." with
  | [i] => whole i && exponent
  | [i, f] => whole i && digits f
  | _ => false

def decimalToken (s : String) : Bool :=
  match (s.replace "E" "e").splitOn "e" with
  | [m] => m == "-0" || decimalMantissa m false
  | [m, e] =>
    let power := if e.startsWith "+" || e.startsWith "-" then (e.drop 1).copy else e
    decimalMantissa m true && digits power
  | _ => false

inductive Json where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | decimal (token : String) (valid : decimalToken token)
  | str (value : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Repr

namespace Json

def field? (v : Json) (name : String) : Option Json :=
  match v with
  | .obj fields => fields.reverse.lookup name
  | _ => none

def string? : Json → Option String
  | .str s => some s
  | _ => none

def u64? : Json → Option Nat
  | .int n => if 0 ≤ n ∧ n < 2^64 then some n.toNat else none
  | _ => none

def i64? : Json → Option Int
  | .int n => if -(2^63) ≤ n ∧ n < 2^63 then some n else none
  | _ => none

theorem signedId (n : Int) (i : Int) :
    (int n).i64? = some i ↔ -(2^63) ≤ n ∧ n < 2^63 ∧ i = n := by
  simp [i64?]; omega

theorem unsignedId (n : Int) (i : Nat) :
    (int n).u64? = some i ↔ n = i ∧ i < 2^64 := by
  simp [u64?]; omega

theorem lastMember (fields : List (String × Json)) (k : String) (v : Json) :
    (obj (fields ++ [(k, v)])).field? k = some v := by
  simp [field?]

private def retain (x : String × Json) (later : List (String × Json)) :=
  if (later.lookup x.1).isSome then later else x :: later

def collapse : Json → Json
  | .obj fields =>
    let entries := fields.map fun x => (x.1, collapse x.2)
    .obj (entries.foldr retain [])
  | .arr values => .arr (values.map collapse)
  | v => v
decreasing_by
  · have h := List.sizeOf_lt_of_mem (by assumption)
    cases x; simp at h ⊢; omega
  · have h := List.sizeOf_lt_of_mem (by assumption)
    simp; omega

def member? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj xs => xs.lookup k
  | _ => none

theorem collapsedMember (fields : List (String × Json)) (key : String) :
    (obj fields).collapse.member? key = ((obj fields).field? key).map collapse := by
  simp only [collapse, member?, field?]
  induction fields with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    simp only [List.map_cons, List.foldr_cons, List.reverse_cons, List.lookup_append, retain]
    by_cases he : key = k
    · subst key
      simp only [ih]
      cases hx : xs.reverse.lookup k <;> simp [hx, ih]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr he]
      split <;> simp [ih, List.lookup_cons, beq_eq_false_iff_ne.mpr he]

private def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n + 87)

def escaped (ch : Char) : String :=
  match ch with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | _ =>
    if ch.toNat < 32 then
      "\\u00" ++ String.singleton (hex (ch.toNat / 16)) ++ String.singleton (hex (ch.toNat % 16))
    else String.singleton ch

def charBytes (ch : Char) : Nat := (escaped ch).utf8ByteSize

def textBytes (s : String) : Nat := (s.toList.map charBytes).sum

def stringBytes (s : String) : Nat := textBytes s + 2

def quoted (s : String) : String := "\"" ++ String.join (s.toList.map escaped) ++ "\""

def compact : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .decimal s _ => s
  | .str s => quoted s
  | .arr xs => "[" ++ String.intercalate "," (xs.map compact) ++ "]"
  | .obj xs => "{" ++ String.intercalate "," (xs.map fun kv => quoted kv.1 ++ ":" ++ compact kv.2) ++ "}"

decreasing_by
  all_goals have h := List.sizeOf_lt_of_mem (by assumption)
  · simp; omega
  · cases kv; simp at h ⊢; omega

def bytes (v : Json) : Nat := v.compact.utf8ByteSize

theorem appendText (s t : String) : textBytes (s ++ t) = textBytes s + textBytes t := by
  simp [textBytes, List.sum_append]

theorem stringCost (s : String) : (str s).bytes = stringBytes s := by
  have joined (cs : List Char) :
      (String.join (cs.map escaped)).utf8ByteSize = (cs.map charBytes).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [charBytes, ih]
  simp only [bytes, compact, quoted, String.utf8ByteSize_append, joined, stringBytes, textBytes]
  change 1 + _ + 1 = _
  omega

private theorem hexSize (n : Nat) (h : n < 16) : (hex n).utf8Size = 1 :=
  (by decide : ∀ i : Fin 16, (hex i.val).utf8Size = 1) ⟨n,h⟩

theorem charBounds (c : Char) :
    c.utf8Size ≤ charBytes c ∧ charBytes c ≤ 6 := by
  unfold charBytes escaped
  split
  all_goals try decide
  split
  · rw [String.utf8ByteSize_append, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, String.utf8ByteSize_singleton,
      hexSize _ (by omega), hexSize _ (by omega)]
    have := c.utf8Size_le_four
    change _ ≤ 4 + 1 + 1 ∧ 4 + 1 + 1 ≤ 6
    omega
  · simp only [String.utf8ByteSize_singleton]
    have := c.utf8Size_le_four
    omega

theorem textBounds (s : String) :
    s.utf8ByteSize ≤ textBytes s ∧ textBytes s ≤ s.utf8ByteSize * 6 := by
  have aux (cs : List Char) :
      (String.ofList cs).utf8ByteSize ≤ (cs.map charBytes).sum ∧
      (cs.map charBytes).sum ≤ (String.ofList cs).utf8ByteSize * 6 := by
    induction cs with
    | nil => decide
    | cons c cs ih =>
      have := charBounds c
      have := c.utf8Size_pos
      simp only [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        List.map_cons, List.sum_cons]
      omega
  simpa [textBytes] using aux s.toList

end Json
end V2

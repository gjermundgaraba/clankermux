namespace V2.Send

def modifierBit (word : String) : Option Nat :=
  match word.toLower with
  | "ctrl" => some 2
  | "shift" => some 1
  | "alt" => some 4
  | "super" => some 8
  | _ => none

def addModifier (mods : Nat) (word : String) : Option Nat := do
  let bit ← modifierBit word
  if mods &&& bit = 0 then some (mods ||| bit) else none

theorem repeated (word : String) (before after : Nat) (accepted : addModifier before word = some after) :
    addModifier after word = none := by
  cases bit : modifierBit word with
  | none => simp [addModifier, bit] at accepted
  | some b =>
    have nonzero : b ≠ 0 := by
      unfold modifierBit at bit
      split at bit <;> simp at bit <;> omega
    simp [addModifier, bit] at accepted
    obtain ⟨free, rfl⟩ := accepted
    simp [addModifier, bit, Nat.and_or_distrib_right, free, nonzero]

def namedKeys : List (String × String) :=
  [("enter", "ENTER"), ("tab", "TAB"), ("esc", "ESCAPE"), ("backspace", "BACKSPACE"),
   ("up", "ARROW_UP"), ("down", "ARROW_DOWN"), ("left", "ARROW_LEFT"), ("right", "ARROW_RIGHT"),
   ("home", "HOME"), ("end", "END"), ("pageup", "PAGE_UP"), ("pagedown", "PAGE_DOWN"),
   ("insert", "INSERT"), ("delete", "DELETE")]

def functionKeys : List String := (List.range 12).map (fun i => s!"f{i + 1}")

def punctuation : List (Char × Char × String) :=
  [('`', '~', "BACKQUOTE"), ('-', '_', "MINUS"), ('=', '+', "EQUAL"),
   ('[', '{', "BRACKET_LEFT"), (']', '}', "BRACKET_RIGHT"), ('\\', '|', "BACKSLASH"),
   (';', ':', "SEMICOLON"), ('\'', '"', "QUOTE"), (',', '<', "COMMA"),
   ('.', '>', "PERIOD"), ('/', '?', "SLASH"),
   ('1', '!', "DIGIT_1"), ('2', '@', "DIGIT_2"), ('3', '#', "DIGIT_3"),
   ('4', '$', "DIGIT_4"), ('5', '%', "DIGIT_5"), ('6', '^', "DIGIT_6"),
   ('7', '&', "DIGIT_7"), ('8', '*', "DIGIT_8"), ('9', '(', "DIGIT_9"), ('0', ')', "DIGIT_0")]

structure Stroke where
  key : String
  mods : Nat
  text : String
  unshifted : Option Char
  shiftConsumed : Bool

private def printableKey (mods : Nat) (c : Char) : Option Stroke := do
  guard (c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160))
  let layout := if c.isAlpha then some (c.toLower, c.toUpper, String.singleton c.toUpper)
    else punctuation.find? fun (plain, shifted, _) => c == plain || c == shifted
  let some (plain, shifted, key) := layout
    | return ⟨"UNIDENTIFIED", mods, String.singleton c, some c, false⟩
  let held := if c == shifted then mods ||| 1 else mods
  let shift := held % 2 == 1
  return ⟨key, held, String.singleton (if shift then shifted else plain), some plain, shift⟩

private def keyToken (mods : Nat) (token : String) : Option Stroke := do
  let name := token.toLower
  if name == "space" || token == " " then
    return ⟨"SPACE", mods, " ", some ' ', false⟩
  if let [c] := token.toList then return ← printableKey mods c
  if let some (_, symbol) := namedKeys.find? (·.1 == name) then
    return ⟨symbol, mods, "", none, false⟩
  let 'f' :: digits := name.toList | none
  let canonical := String.ofList ('f' :: digits.dropWhile (· == '0'))
  guard (functionKeys.contains canonical)
  return ⟨canonical.toUpper, mods, "", none, false⟩

private def keyParts (mods : Nat) : List String → Option Stroke
  | [] => none
  | [key] => keyToken mods key
  | ["", ""] => keyToken mods "+"
  | word :: rest => (addModifier mods word).bind fun m => keyParts m rest

def parseKey (name : String) : Option Stroke :=
  keyParts 0 (name.splitOn "+")

end V2.Send

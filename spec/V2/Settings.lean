module
public import V2.Limits
@[expose] public section
namespace V2.Settings

def white (c : Char) : Bool :=
  let n := c.toNat
  (0x09 ≤ n && n ≤ 0x0d) || (0x2000 ≤ n && n ≤ 0x200a) ||
    [0x20,0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains n

def trim (cs : List Char) := ((cs.dropWhile white).reverse.dropWhile white).reverse

def decimal (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else some (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

def lexical (s : String) : Option (Nat × String) := do
  let text := trim s.toList
  let ds := text.takeWhile Char.isDigit
  let n ← decimal ds
  if n < 2^64 then
    some (n, (String.ofList (trim (text.dropWhile Char.isDigit))).toLower)
  else none

def multiplier (suffix : String) : Option Nat :=
  if suffix = "" ∨ suffix = "b" then some 1
  else if suffix = "k" ∨ suffix = "kib" then some 1024
  else if suffix = "m" ∨ suffix = "mib" then some 1048576
  else if suffix = "g" ∨ suffix = "gib" then some 1073741824
  else if suffix = "kb" then some 1000
  else if suffix = "mb" then some 1000000
  else if suffix = "gb" then some 1000000000
  else none

def bytes (max value : Nat) (suffix : String) : Option Nat := do
  let factor ← multiplier suffix
  let n := value * factor
  if n < 2^53 ∧ n < max then some n else none

def parseSize (max : Nat) (s : String) := (lexical s).bind fun (n, u) => bytes max n u

def parseRing (max : Nat) (s : String) := (parseSize max s).filter (· != 0)

structure Overrides where
  ring : Option Nat
  scrollback : Option Nat
  removeGrace : Option Nat

def apply (initial : Limits) (args : Overrides) : Limits :=
  { initial with
    ring := args.ring.getD initial.ring
    scrollback := args.scrollback.getD initial.scrollback
    removeGrace := args.removeGrace.getD initial.removeGrace }

def Admitted (max : Nat) (args : Overrides) : Prop :=
  (∀ n ∈ args.ring, ∃ s, parseRing max s = some n) ∧
  (∀ n ∈ args.scrollback, ∃ s, parseSize max s = some n) ∧
  (∀ n ∈ args.removeGrace, n < 2^64)

def Established (max : Nat) (l : Limits) : Prop :=
  (0 < l.ring ∧ l.ring < 2^53 ∧ l.ring < max) ∧
  (l.scrollback < 2^53 ∧ l.scrollback < max) ∧
  l.removeGrace < 2^64 ∧
  cap l.ring max = l.ring ∧ cap l.scrollback max = l.scrollback ∧
  outputOffsetLen < l.maxFrame ∧ l.maxFrame ≤ 2^32 - 1 ∧
  headerLen + l.maxFrame ≤ max ∧ l.controlBody ≤ l.maxFrame ∧ l.helloTimeout = 10000

private theorem accepted {max n : Nat} {s : String}
    (h : parseSize max s = some n) : n < 2^53 ∧ n < max := by
  obtain ⟨⟨value, suffix⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  unfold bytes at h
  cases eq : multiplier suffix <;> simp_all
  exact h.2 ▸ h.1

theorem establish {max : Nat} (target : 2^32 - 1 ≤ max) (args : Overrides)
    (h : Admitted max args) : Established max (apply Limits.defaults args) := by
  obtain ⟨hr, hs, hg⟩ := h
  have r : 0 < args.ring.getD Limits.defaults.ring ∧ args.ring.getD Limits.defaults.ring < 2^53 ∧
      args.ring.getD Limits.defaults.ring < max := by
    cases eq : args.ring with
    | none => simp [Limits.defaults]; omega
    | some n =>
      obtain ⟨_, good⟩ := hr n eq
      simp only [parseRing, Option.filter_eq_some_iff, bne_iff_ne] at good
      exact ⟨Nat.pos_of_ne_zero good.2, accepted good.1⟩
  have s : args.scrollback.getD Limits.defaults.scrollback < 2^53 ∧ args.scrollback.getD Limits.defaults.scrollback < max := by
    cases eq : args.scrollback with
    | none => simp [Limits.defaults]; omega
    | some n =>
      obtain ⟨_, good⟩ := hs n eq
      exact accepted good
  have g : args.removeGrace.getD Limits.defaults.removeGrace < 2^64 := by
    cases eq : args.removeGrace with
    | none => decide
    | some n => exact hg n eq
  exact ⟨r, s, g, Nat.min_eq_left (Nat.le_of_lt r.2.2), Nat.min_eq_left (Nat.le_of_lt s.2), Limits.outputRoom,
    Limits.frameFits32, Nat.le_trans (by change headerLen + Limits.defaults.maxFrame ≤ 2^32 - 1; decide) target, Limits.controlFits, rfl⟩

end V2.Settings

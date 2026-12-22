import V2.Size

namespace V2.Client.CliLink

structure Window where
  cols : Nat
  rows : Nat
  pixelWidth : Nat
  pixelHeight : Nat

def cell (pixels count : Nat) : Option Nat :=
  if pixels = 0 then none else some (pixels / count)

def outer : Option Window → Size.Report
  | none => ⟨⟨80,24⟩,none,none,none⟩
  | some w =>
    let cols := max 1 w.cols
    let rows := max 1 w.rows
    ⟨⟨cols,rows⟩,cell w.pixelWidth cols,cell w.pixelHeight rows,none⟩

def writable (connected readOnly : Bool) := connected && !readOnly

def viewport (connected readOnly : Bool) (w : Option Window) :=
  if writable connected readOnly then some (outer w) else none

def active (policy : Size.Policy) (inUse connected readOnly : Bool) (w : Option Window) :=
  if policy = .latest ∧ !inUse then none else viewport connected readOnly w

theorem difference (policy : Size.Policy) (inUse connected readOnly : Bool) (w : Option Window) :
    active policy inUse connected readOnly w ≠ viewport connected readOnly w ↔
      policy = .latest ∧ inUse = false ∧ writable connected readOnly := by
  cases policy <;> cases inUse <;> simp [active,viewport]

theorem inactive (w : Option Window) :
    active .latest false true false w = none ∧ viewport true false w = some (outer w) := by
  simp [active,viewport,writable]

def send (connected readOnly : Bool) (length : Nat) :=
  writable connected readOnly && length != 0

theorem suppressed (n : Nat) :
    send true true n = false ∧ send false false n = false ∧ send true false 0 = false := by
  simp [send,writable]

inductive Failure where
  | io | protocol | desync | server | closed
  deriving DecidableEq

def retry : Option Failure → Bool
  | some .protocol | some .server => false
  | _ => true

theorem again (why : Option Failure) :
    retry why = false ↔ why = some .protocol ∨ why = some .server := by
  cases why with
  | none => decide
  | some e => cases e <;> decide

def pause (previous : Option Nat) :=
  let sleep := previous.getD 250000000
  (sleep,min 5000000000 (2 * sleep))

theorem ceiling (previous : Option Nat) : (pause previous).2 ≤ 5000000000 :=
  Nat.min_le_left _ _

inductive Phase where
  | connecting | reopening

inductive Recovery where
  | stop
  | wait (previous : Option Nat)

def recover (phase : Phase) (reason : Failure) (backoff : Nat) : Recovery :=
  match phase with
  | .connecting => if retry (some reason) then .wait (some backoff) else .stop
  | .reopening => .wait none

theorem phases :
    recover .connecting .protocol 1000000000 = .stop ∧
    recover .connecting .io 1000000000 = .wait (some 1000000000) ∧
    recover .reopening .protocol 1000000000 = .wait none ∧
    (pause none).1 = 250000000 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end V2.Client.CliLink

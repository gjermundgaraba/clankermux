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

def advertised (ids : List String) := decide ("active-size" ∈ ids)

def offerSize (automatic negotiated readOnly : Bool) :=
  !readOnly && !(automatic && negotiated)

inductive Update where
  | silent | legacy | follow
  deriving DecidableEq

def viewport (connected readOnly negotiated pending : Bool) : Update :=
  if !writable connected readOnly then .silent
  else if !negotiated then .legacy
  else if pending then .silent else .follow

def restored (connected readOnly negotiated : Bool) (previous : Option Size.Report)
    (now : Size.Report) (running : Option Size.Policy) : Update :=
  match previous, running with
  | some before, some policy =>
    if writable connected readOnly && negotiated && (policy != .latest || before != now)
    then .follow else .silent
  | _, _ => .silent

theorem takeover (readOnly : Bool) :
    offerSize false true readOnly = !readOnly ∧ offerSize true true readOnly = false ∧
    offerSize true false readOnly = !readOnly := by
  cases readOnly <;> decide

theorem restart (w : Size.Report) :
    restored true false true (some w) w (some .latest) = .silent ∧
    restored true false true (some w) w (some .smallest) = .follow ∧
    restored true false true (some w) w (some .fixed) = .follow ∧
    viewport true false true true = .silent ∧ viewport true false true false = .follow ∧
    viewport true false false true = .legacy := by
  simp [restored,viewport,writable]

def send (connected readOnly : Bool) (length : Nat) :=
  writable connected readOnly && length != 0

theorem suppressed (n : Nat) :
    send true true n = false ∧ send false false n = false ∧ send true false 0 = false := by
  simp [send,writable]

inductive Batch where
  | quiet
  | input (queued : Bool)
  | claimed (queued : Bool)
  | claimOnly
  deriving DecidableEq

def batch (connected readOnly : Bool) (length : Nat)
    (negotiated typed claimOk inputOk : Bool) : Batch :=
  if !send connected readOnly length then .quiet
  else if negotiated && typed then
    if claimOk then .claimed inputOk else .claimOnly
  else .input inputOk

theorem outcomes :
    batch true true 1 true true true true = .quiet ∧
    batch true false 1 false true true true = .input true ∧
    batch true false 1 true false true true = .input true ∧
    batch true false 1 true true false true = .claimOnly ∧
    batch true false 1 true true true false = .claimed false ∧
    batch true false 1 true true true true = .claimed true := by
  decide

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

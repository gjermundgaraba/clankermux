import V2.Wire
import V2.Settings

namespace V2.Client.KeyEvent

structure Key where
  code : Nat
  mods : Nat
  deriving DecidableEq, Repr

structure Event where
  key : Key
  kind : Nat
  deriving DecidableEq, Repr

def decimal (field : WireBytes) : Option Nat :=
  let chars := field.map (fun b => Char.ofNat b.toNat)
  let ds := match chars with
    | '+' :: rest => rest
    | _ => chars
  if ds.all Char.isDigit then (Settings.decimal ds).filter (· < 2^32) else none

def modifiers (xs : WireBytes) : Option (Nat × Nat) := do
  let parts := xs.splitOn 58
  let mask ← parts[0]?
  let value ← if mask.isEmpty then some 0 else decimal mask
  let event ← match parts[1]? with
    | none => some 1
    | some chars => decimal chars
  pure ((value - 1) &&& 0xffffff3f, event)

def payload (body : WireBytes) : Option Event := do
  guard (String.fromUTF8? ⟨(body.map (fun b => UInt8.ofNat b.toNat)).toArray⟩).isSome
  let fields := body.splitOn 59
  let codes ← fields[0]?
  let first ← (codes.splitOn 58)[0]?
  let code ← decimal first
  let (mods, event) ← match fields[1]? with
    | none => some (0,1)
    | some bytes => modifiers bytes
  pure ⟨⟨code,mods⟩,event⟩

def parse (seq : WireBytes) : Option Event := do
  guard (seq.take 2 == [27,91])
  let body := seq.drop 2
  guard (body.getLast? == some 117)
  payload body.dropLast

def key (seq : WireBytes) : Option Key := do
  let event ← parse seq
  guard (event.kind != 3)
  pure event.key

def release (seq : WireBytes) := (parse seq).any (fun event => event.kind == 3)

theorem disjoint (seq : WireBytes) :
    release seq = true → key seq = none := by
  unfold release key
  cases parse seq with
  | none => simp
  | some e =>
    simp
    intro h
    simp [h,guard]

def sequence (body : String) : WireBytes :=
  [27,91] ++ body.toByteArray.data.toList.map UInt8.toBitVec ++ [117]

theorem examples :
    key (sequence "92;197:2") = some ⟨92,4⟩ ∧
    key (sequence "100::68;;") = some ⟨100,0⟩ ∧
    release (sequence "100;:3") = true ∧
    key (sequence "100;1:3") = none ∧
    key (sequence "100;:") = none ∧
    key (sequence "+4294967295;0") = some ⟨4294967295,0⟩ ∧
    key (sequence "4294967296") = none ∧
    key [27,91,49,59,59,255,117] = none := by decide

end V2.Client.KeyEvent

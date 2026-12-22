import V2.KeyEvent
import V2.KeyScan

namespace V2.Client.KeyRoute

def control (byte : BitVec 8) : Nat :=
  let v := byte.toNat
  if 1 ≤ v ∧ v ≤ 26 then v + 96
  else if 27 ≤ v ∧ v ≤ 31 then v + 64
  else if v = 127 then 63
  else if v = 0 then 32
  else v

def shortcut (byte : BitVec 8) (unit : WireBytes) : Bool :=
  decide (unit = [byte]) || decide (KeyEvent.key unit = some ⟨control byte,4⟩)

def quit (unit : WireBytes) : Bool :=
  decide (unit = [100]) || decide (KeyEvent.key unit = some ⟨100,0⟩)

structure State where
  armed : Option WireBytes
  out : WireBytes
  deriving DecidableEq, Repr

inductive Decision where
  | proceed (next : State)
  | detach (out : WireBytes)
  deriving DecidableEq, Repr

def step (byte : BitVec 8) (s : State) (unit : WireBytes) : Decision :=
  match s.armed with
  | none =>
    if shortcut byte unit then .proceed ⟨some unit,s.out⟩ else .proceed ⟨none,s.out ++ unit⟩
  | some held =>
    if KeyEvent.release unit then .proceed ⟨some (held ++ unit),s.out⟩
    else if quit unit then .detach s.out
    else
      let send := if shortcut byte unit then s.out else s.out ++ held
      .proceed ⟨none,send ++ unit⟩

def width (strings : Bool) (input : WireBytes) :=
  match KeyScan.scan strings input with
  | .plain _ => 1
  | .incomplete => input.length
  | .sequence n => n

theorem advances (mode : Bool) (input : WireBytes) (ne : input ≠ []) :
    0 < width mode input ∧ width mode input ≤ input.length := by
  obtain ⟨b,xs,rfl⟩ := List.exists_cons_of_ne_nil ne
  have h := KeyScan.progress mode b xs
  unfold width
  cases hs : KeyScan.scan mode (b :: xs) <;> rw [hs] at h <;> simp [KeyScan.Width] at h ⊢ <;> omega

def route (byte : BitVec 8) (mode : Bool) (s : State) (input : WireBytes) : Decision :=
  if _empty : input = [] then .proceed s else
    let n := width mode input
    match step byte s (input.take n) with
    | .detach out => .detach out
    | .proceed next => route byte mode next (input.drop n)
termination_by input.length
decreasing_by
  have := advances mode input _empty
  simp
  omega

open KeyEvent in
theorem examples :
    route 28 false ⟨none,[]⟩ [97,28,120,28,100,98] = .detach [97,28,120] ∧
    route 1 false ⟨none,[]⟩ [1,100] = .detach [] ∧
    route 1 false ⟨none,[]⟩ [1,101] = .proceed ⟨none,[1,101]⟩ ∧
    step 28 ⟨none,[]⟩ (sequence "92;197:2") = .proceed ⟨some (sequence "92;197:2"),[]⟩ ∧
    step 28 ⟨some [28],[]⟩ (sequence "92;5:3") =
      .proceed ⟨some ([28] ++ sequence "92;5:3"),[]⟩ ∧
    step 28 ⟨some [28],[97]⟩ (sequence "100;;100") = .detach [97] ∧
    step 28 ⟨some [28],[]⟩ (sequence "100;5") =
      .proceed ⟨none,[28] ++ sequence "100;5"⟩ ∧
    step 28 ⟨some (sequence "92;5"),[]⟩ [28] = .proceed ⟨none,[28]⟩ := by decide +kernel

end V2.Client.KeyRoute

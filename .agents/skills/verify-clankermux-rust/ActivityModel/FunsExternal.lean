module
public import ActivityModel.Types
public import KeyScan.Funs
public import KeyEvent.Funs
public import AttachmentEndModel.FunsExternal
public import Model.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace sizing

abbrev core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type} :=
  @closing.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all T F

def core.num.U8.is_ascii_digit (b : Std.U8) := ok (48 ≤ b.val && b.val ≤ 57)

def alloc.vec.Vec.as_slice {T : Type} (_ : Type) (v : alloc.vec.Vec T) := ok (alloc.vec.Vec.deref v)

noncomputable def vt.scan (s : Slice Std.U8) (strings : Bool) : Result vt.ActivityScan := do
  let part ← key_scan.scan s strings
  match part with
  | .Plain n => ok (.Plain n)
  | .Sequence n => ok (.Sequence n)
  | .Incomplete => ok .Incomplete

noncomputable def vt.kitty_key (s : Slice Std.U8) : Result (Option vt.KittyKey) := do
  let k ← key_event.kitty_key s
  ok (k.map fun key => ⟨key.code,key.mods⟩)

end sizing

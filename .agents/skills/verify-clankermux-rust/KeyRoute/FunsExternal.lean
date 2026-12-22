module
public import KeyRoute.Types
public import KeyEvent.Funs
public import KeyScan.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace key_route
noncomputable section

def Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type} {n : Std.Usize}
    (eq : core.cmp.PartialEq T U) (s : Slice T) (a : Array U n) :=
  core.slice.cmp.PartialEqSlice.eq eq s (Slice.from a.val (by scalar_tac))

abbrev Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type} {n : Std.Usize} :=
  @Slice.Insts.CoreCmpPartialEqArray.eq T U n

def vt.kitty_key (s : Slice Std.U8) : Result (Option vt.KittyKey) := do
  let k ← key_event.kitty_key s
  ok (k.map fun key => ⟨key.code,key.mods⟩)

abbrev vt.kitty_release := key_event.kitty_release

def vt.scan (s : Slice Std.U8) (strings : Bool) : Result vt.RouteSpan := do
  let span ← key_scan.scan s strings
  match span with
  | .Sequence n => ok (.Sequence n)
  | .Plain n => ok (.Plain n)
  | .Incomplete => ok .Incomplete

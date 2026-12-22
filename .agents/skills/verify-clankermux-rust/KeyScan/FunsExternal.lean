module
public import KeyScan.Types
public import Recent.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

namespace key_scan
noncomputable section

abbrev core.slice.Slice.first {T : Type} := @entry.core.slice.Slice.first T

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    {T P : Type} (test : core.ops.function.FnMut P T Bool)
    (it : core.slice.iter.Iter T) (state : P) :
    Result (Option Std.Usize × core.slice.iter.Iter T) := do
  let (n, rest) ← recent.locate test (it.slice.val.drop it.i) state
  let next := { it with i := it.slice.val.length - rest.length }
  match n with
  | none => ok (none, next)
  | some i => do
    let idx ← UScalar.tryMk .Usize i
    ok (some idx, next)

end
end key_scan

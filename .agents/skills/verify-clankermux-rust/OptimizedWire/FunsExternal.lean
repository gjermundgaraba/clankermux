module
public import OptimizedWire.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def core.slice.iter.Iter.new {T : Type} (s : Slice T) := core.slice.Slice.iter s

def core.iter.traits.iterator.Iterator.find.default {I P T : Type}
    (d : core.iter.traits.iterator.Iterator I T)
    (p : core.ops.function.FnMut P T Bool)
    (it : I) (f : P) : Result (Option T × I) := do
  let (x, rest) ← d.next it
  match x with
  | none => ok (none, rest)
  | some x =>
    let (hit, f') ← p.call_mut f x
    if hit then ok (some x, rest) else
      core.iter.traits.iterator.Iterator.find.default d p rest f'
partial_fixpoint

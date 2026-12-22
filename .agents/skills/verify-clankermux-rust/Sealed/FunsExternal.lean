module
public import Sealed.Types
public import Model.FunsExternal
@[expose] public section
open Aeneas.Std

namespace sealed

def core.bool.Bool.then_some {T : Type} (b : Bool) (x : T) : Result (Option T) :=
  .ok (if b then some x else none)

end sealed

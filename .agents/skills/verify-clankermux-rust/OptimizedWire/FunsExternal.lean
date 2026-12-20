module
public import Library
public import OptimizedWire.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def core.slice.iter.Iter.new {T : Type} (s : Slice T) := core.slice.Slice.iter s

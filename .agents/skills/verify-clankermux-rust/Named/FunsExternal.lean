module
public import Named.Types
public import Library
@[expose] public section
open Aeneas Aeneas.Std Result

namespace named

def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq (s : String) (t : Str) :
    Result Bool := do
  let k ← alloc.string.String.as_str s
  Str.Insts.CoreCmpPartialEqStr.eq k t

end named

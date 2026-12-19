module
public import Log.Types
@[expose] public section
open Aeneas Aeneas.Std

structure core.slice.iter.Chunks (T : Type) where
  rest : Slice T
  width : Std.Usize

abbrev std.time.Instant := Nat

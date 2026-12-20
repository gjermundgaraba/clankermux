module
public import Num.Types
public import Parking.Types
@[expose] public section

abbrev codec.F64 := UInt64
abbrev codec.Iter (T : Type) := List T

namespace codec
open Aeneas Aeneas.Std

abbrev Target := Unit

inductive Encoded where
  | null
  | flag (v : Bool)
  | signed (v : Std.I64)
  | unsigned (v : Std.U64)
  | text (v : String)
  | variant (typeName : Str) (index : Std.U32) (key : Str)
  | record (typeName : Str) (count : Std.Usize) (fields : List (Str × Option Encoded))

structure Writer where
  title : Str
  count : Std.Usize
  fields : List (Str × Option Encoded)

end codec

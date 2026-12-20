module
public import Marker.Types
public import Held.Types
public import Gate.FunsExternal
public import Model.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std
namespace delivery
abbrev Bytes := alloc.vec.Vec Std.U8

structure Outcome where
  writes : Bytes
  success : Bool

structure Seen where
  detached : Bool
  text : Option String
  capacity : Nat
  before : Bytes

structure Oracle where
  results : List Outcome
  calls : List Seen

abbrev core.str.error.Utf8Error := Unit
abbrev Decode := Slice Std.U8 → Option (String × Option String)
abbrev Loss := String → Option Bytes

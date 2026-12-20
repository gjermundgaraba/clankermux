module
public import Child.Types
@[expose] public section
open Aeneas Aeneas.Std

abbrev direct.proto.message.SendWait := Nat

structure direct.Table (T : Type) where
  parseKey : String → Option T
  decodeData : String → Option (alloc.vec.Vec Std.U8)

structure direct.Engine (T : Type) where
  mode : Std.U16 → Option Bool
  paste : List UInt8 → Bool → Option (alloc.vec.Vec Std.U8)
  init : Bool
  stroke : Nat → T → Option (alloc.vec.Vec Std.U8)

abbrev direct.KeyEncoder := Nat

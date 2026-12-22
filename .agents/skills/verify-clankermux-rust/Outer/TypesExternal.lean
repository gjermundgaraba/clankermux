module
public import Recent.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace outer

structure Sensor (Part Signature : Type) where
  scan : List Std.U8 → Bool → Part
  shape : List Std.U8 → Option Signature
  time : Nat → Nat

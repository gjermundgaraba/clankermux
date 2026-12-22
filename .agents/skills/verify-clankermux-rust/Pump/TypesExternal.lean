module
public import Greeting.FunsExternal
public import WriteTurn.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace pump

abbrev proto.frame.Header := _root_.proto.frame.Header
abbrev Decoder := greeting.Decoder
abbrev WireError := greeting.WireError
abbrev RoutingError := Sum arrival.Error delivery.Error
abbrev Writer := greeting.Writer

structure Calls (T : Type) where
  shutdown : Option Std.Usize
  order : List (Option T)

structure Routes where
  verdict : proto.frame.Header → departure.Bytes → Option RoutingError
  attempted : List (proto.frame.Header × departure.Bytes)

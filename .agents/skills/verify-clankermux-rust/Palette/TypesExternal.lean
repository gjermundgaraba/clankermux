module
public import Query.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace palette

abbrev Rgb := query.Rgb
abbrev Keep := query.Effects × query.Shades
abbrev Port := query.Port
abbrev Code := query.Code
abbrev Done := query.Ticket
abbrev Error := Unit
abbrev Parse := Str → Option Rgb

abbrev Apply := core.result.Result Unit Unit
structure Driver where
  applied : List (query.ColorKind × Option Rgb × Apply)
  sets : Nat → query.ColorKind → Option Rgb → Apply
  read : Std.U16 → core.result.Result Bool Unit

structure Channels where
  encoder : query.Encoder
  encoded : List (query.ColorScheme × alloc.vec.Vec Std.U8)
  sent : query.Seen

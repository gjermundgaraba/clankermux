module
public import ClientStep.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace query

abbrev core.num.niche_types.NonZeroU32Inner := Unit
abbrev core.num.nonzero.NonZero (T _ : Type) := T

abbrev Port := input.Live
abbrev Ticket := Nat
abbrev Code := input.proto.message.ErrorCode
abbrev Posted := core.result.Result Unit (Code × String)
abbrev Seen := List (Port × alloc.vec.Vec Std.U8 × Option Ticket × Posted)
abbrev Shades := Std.U8 → Std.U8 → Std.U8 → Bool

abbrev Buffer := Std.Array Std.U8 32#usize
abbrev Encoder := Std.I32 → Std.Usize → Buffer → Std.Usize → Buffer × Std.Usize

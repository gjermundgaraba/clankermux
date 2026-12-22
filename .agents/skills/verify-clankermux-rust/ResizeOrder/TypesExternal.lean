module
public import Model.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace resize_order

abbrev proto.message.SizePolicy := entry.proto.message.SizePolicy
abbrev proto.message.Profile := entry.proto.message.Profile
abbrev proto.message.ViewportIntent := entry.proto.message.ViewportIntent

scoped instance {α : Type} : Discriminant (Option α) Std.Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

end resize_order

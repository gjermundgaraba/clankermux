module
public import Model.Funs
public import Order.Funs
@[expose] public section
open Aeneas Aeneas.Std

namespace visit

abbrev proto.message.Session := entry.proto.message.Session
abbrev Slot := order.Slot
abbrev Capture := entry.pages.Session
abbrev Terminals := Std.U64 → Capture × Std.U64
abbrev Codec := pages.Codec proto.message.Session

end visit

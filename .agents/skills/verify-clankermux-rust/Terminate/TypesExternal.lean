module
public import Inbox.Types
public import Departure.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace terminate

abbrev Frame := delivery.Frame
abbrev Port := inbox.Sender Frame
abbrev Log := inbox.Posts Frame
abbrev Encode := delivery.Loss
abbrev Pending := List (Std.I64 × Std.Usize)
abbrev Channels (T : Type) := alloc.vec.Vec (Std.U32 × T)

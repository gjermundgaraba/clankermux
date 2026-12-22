module
public import Terminate.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace arrival

abbrev proto.message.ErrorCode := delivery.proto.message.ErrorCode
abbrev proto.message.Numbered := entry.proto.message.Numbered
abbrev serde_json.value.Value := Std.Usize

structure Decode (F R E N : Type) where
  reply : F → Except Std.Usize R
  error : F → Except Std.Usize E
  event : F → Except Std.Usize N

abbrev Remaining (T : Type) := List (Std.I64 × T)
abbrev Port := inbox.Sender proto.message.Numbered
abbrev Posted := inbox.Posts proto.message.Numbered
abbrev Log (T : Type) := List (Std.Usize × T × Bool)

structure Endpoint (T : Type) where
  key : Std.Usize
  accepted : T → Bool

structure Pair where
  sender : inbox.tokio.sync.mpsc.unbounded.UnboundedSender (inbox.Queued proto.message.Numbered)

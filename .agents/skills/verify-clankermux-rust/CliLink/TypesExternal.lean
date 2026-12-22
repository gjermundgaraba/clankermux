module
public import Settle.Types
@[expose] public section
namespace cli_link

abbrev proto.message.ErrorCode := gate.proto.message.ErrorCode
abbrev proto.message.Profile := client_step.proto.message.Profile
abbrev Receiver := Nat
abbrev Connecting := Nat
abbrev History (T : Type) := List (T × Bool)
abbrev activity.Activity := List (List Aeneas.Std.U8)
abbrev Observation := activity.Activity → List Aeneas.Std.U8 → Bool
abbrev proto.message.Welcome := client_step.proto.message.Welcome
abbrev Opening (S T : Type) := Bool → Bool → S → T

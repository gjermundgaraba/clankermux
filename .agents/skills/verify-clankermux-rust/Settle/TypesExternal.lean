module
public import Arrival.FunsExternal
public import Departure.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace settle

abbrev ErrorMessage := arrival.proto.message.ErrorMessage
abbrev Receiver := departure.Response
abbrev Object := departure.Object
abbrev Initial := departure.Error
abbrev Value := arrival.serde_json.value.Value
abbrev Typed := Nat

inductive Action where
  | wait (rx : Receiver)
  | status
  | decode (v : Value)

structure Connection where
  source : departure.Connection
  answered : Receiver → Option arrival.Response
  endedWith : Option Std.Usize
  parse : Value → Except Std.Usize Typed
  history : List Action

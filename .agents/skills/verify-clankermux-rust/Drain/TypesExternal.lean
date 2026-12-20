module
public import Marker.Types
public import V2.Drain
@[expose] public section
open Aeneas Aeneas.Std V2.OutputLog
namespace drain.env

inductive io.Error where
  | eio
  | interrupted
  | failed

structure Trace where
  polls : List Poll
  flushed : Bool
  pending : Bool
  events : List Effect

abbrev Bytes := List UInt8

structure Buffer where
  capacity : Nat
  data : Bytes

abbrev Source := Unit
abbrev Guard := Read
abbrev Shared := Std.U64
abbrev File := Unit
abbrev Notify := Bool

abbrev Input := Unit
abbrev Writer := Unit
abbrev CancellationToken := Unit
abbrev Status := logcheck.proto.message.Exit

structure Child where
  supervised : Status
  waited : Option Status

inductive Start where
  | managed (handle : Shared)
  | spawn

inductive Stop where
  | abort
  | join

structure Joined where
  setup : List Start
  cleared : Option Shared
  writer : List Stop

abbrev Published := core.result.Result marker.env.Receipt marker.env.io.Error

inductive Call where
  | publish (id : Str) (value : logcheck.Completion) (result : Published)
  | send (value : Option logcheck.Completion)
  | ended (handle : Shared) (exit : Status)
  | retire (id : Str)

structure History where
  directoryPath : Option marker.env.Path
  calls : List Call

end drain.env

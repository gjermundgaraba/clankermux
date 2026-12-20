module
public import Direct.Types
public import Inbox.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace client_step

abbrev proto.message.Session := client.proto.message.Session
abbrev proto.message.Exit := client.proto.message.Exit
abbrev Payload := alloc.vec.Vec Std.U8

structure Decode where
  resized : Payload → Except String (Std.U64 × Std.U64 × Std.U16 × Std.U16)
  exited : Payload → Except String (Std.U64 × Std.U64 × proto.message.Exit)
  gap : Payload → Except String (Std.U64 × Std.U64)
  closed : Payload → Except String (delivery.proto.message.ClosedReason × Option String)
  error : Payload → Except String (Option Std.I64 × gate.proto.message.ErrorCode × String)

abbrev Calls (T U : Type) := List (T × Option U × Option proto.message.Session)

inductive Effect where
  | write (bytes : List Std.U8)
  | flush

abbrev WriteResult := core.result.Result Unit Unit
abbrev Attempts := List (Effect × WriteResult)

structure Console where
  done : Attempts
  result : Attempts → Effect → WriteResult

inductive Applied where
  | write (bytes : List Std.U8)
  | resize (cols rows : Std.U16) (cw ch : Std.U32) (success : Bool)

structure Terminal (H : Type) where
  value : H
  calls : List Applied
  update : H → List Std.U8 → H
  size : H → Std.U16 → Std.U16 → Std.U32 → Std.U32 → Bool × H

inductive Request where
  | push (bytes : List Std.U8)
  | scan | ready | drain

structure Returned (H : Type) where
  terminal : Option (Terminal H)
  finished : Bool
  into : core.result.Result (Terminal H) Unit
  drain : core.result.Result Unit Unit
  result : core.result.Result Unit Unit

structure Reader (H : Type) where
  data : List Std.U8
  calls : List Request
  begin : List Std.U8 → Returned H
  append : Terminal H → List Std.U8 → Returned H

structure EngineState (H : Type) where
  terminal : Option (Terminal H)
  finished : Bool
  into : core.result.Result (Terminal H) Unit
  drain : core.result.Result Unit Unit

inductive Setup (H : Type) where
  | create (handler : H)
  | bound (limit : Std.Usize)

structure Factory (H : Type) where
  calls : List (Setup H)
  create : H → Option (EngineState H)
  configure : EngineState H → Std.Usize → Returned H

end client_step

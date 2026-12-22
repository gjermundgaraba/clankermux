module
public import Rgb.Types
public import Wire.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace departure

abbrev proto.message.Peer := client_step.proto.message.Peer
abbrev Bytes := alloc.vec.Vec Std.U8
abbrev Tag := _root_.proto.frame.FrameType

inductive Body where
  | request (id : Std.I64) (method : String) (params : Nat)
  | openChannel (request : client_step.proto.message.Open)
  | other (key : Nat)

inductive Observed where
  | serialize (body : Body)
  | ended
  | offer (frame : Bytes)
  | newInbox (capacity : Std.Usize) (key : Nat)
  | locked
  | occupied (channel : Std.U32)
  | register (channel : Std.U32) (key : Nat)
  | allocate (id : Std.I64)
  | pair (key : Nat)
  | insert (id : Std.I64) (key : Nat)
  | remove (id : Std.I64)

abbrev Sent := List Observed

structure Env where
  pack : Tag → Std.U32 → Slice Std.U8 → Result Bytes
  encode : Tag → Std.U32 → Body → Bytes
  json : Body → Except String Bytes
  prior : Option Std.Usize
  sent : Bytes → Option Std.Usize
  atLock : Option Std.Usize
  occupied : Std.U32 → Bool
  next : Std.I64
  reply : Nat
  inbox : Nat

abbrev proto.message.Open := client_step.proto.message.Open
abbrev Object := Nat
abbrev Sender := Nat
abbrev Receiver := Nat
abbrev ReplySender := Nat
abbrev Response := Nat

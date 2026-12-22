module
public import CliLink.Types
public import Wire.Funs
@[expose] public section
open Aeneas Aeneas.Std
namespace greeting

abbrev proto.message.Welcome := client_step.proto.message.Welcome
abbrev proto.message.ErrorMessage := arrival.proto.message.ErrorMessage
abbrev Decoder := _root_.proto.frame.FrameDecoder
abbrev WireError := _root_.proto.frame.FrameError

structure Parser where
  welcome : List (BitVec 8) → Except Std.Usize proto.message.Welcome
  error : List (BitVec 8) → Except Std.Usize proto.message.ErrorMessage

abbrev Encoder := Std.U8 → Std.U32 → Std.U32 → String → String → Option String → List String → departure.Bytes

structure Writer where
  write : List Std.U8 → Option Std.Usize
  flushed : Option Std.Usize
  log : List (Option (List Std.U8))

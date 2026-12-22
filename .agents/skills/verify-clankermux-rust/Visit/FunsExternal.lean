module
public import Visit.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace visit

def core.option.Option.as_mut {T : Type} (value : Option T) :
    Result (Option T × (Option T → Option T)) :=
  ok (value, fun updated => value.bind fun _ => updated)

def Slot.lock (slot : Slot) (terminals : Terminals) : Result (Option Locked) :=
  let (terminal, issued) := terminals slot.shared
  ok (some ⟨terminal, issued⟩)

def Slot.observe (slot : Slot) (issued : Std.U64) (row : proto.message.Session) : Result Slot :=
  order.Slot.observe slot issued row

def Locked.to_proto (locked : Locked) (inspect : Bool) : Result proto.message.Session :=
  locked.terminal.to_proto inspect

def serde_json.to_writer (codec : Codec) (buffer : alloc.vec.Vec Std.U8)
    (row : proto.message.Session) : Result (Option Unit × alloc.vec.Vec Std.U8) :=
  entry.pages.serde_json.to_writer codec buffer row

end visit

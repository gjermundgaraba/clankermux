module
public import Model.Funs
public import TextFilter.Types
public import Charges.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

def text_filter.alloc.string.String.push (s : String) (c : Char) := ok (s.push c)

noncomputable abbrev text_filter.proto.frame.json_char_len := _root_.proto.frame.json_char_len

namespace text_filter
def Char.Insts.CoreCmpPartialEqChar.eq (x y : Char) := ok (x == y)
def Char.Insts.CoreCmpPartialOrdChar.partial_cmp (x y : Char) : Result (Option Ordering) :=
  ok (some (compare x.toNat y.toNat))
def core.option.Option.replace {T : Type} (o : Option T) (v : T) := ok (o, some v)
def ascii (b : Std.U8) := ok (Char.ofNat b.val)
def decode (v : Slice Std.U8) :=
  ok ((v.val.map (fun x => x.val.toUInt8)).toByteArray.utf8DecodeChar? 0)
end text_filter

def text_filter.is_ground (v : entry.vt.Vt) :=
  entry.vt.Vt.Insts.CoreCmpPartialEqVt.eq v .Ground

def text_filter.vt.Vt.feed (v : entry.vt.Vt) (b : Std.U8) : Result (text_filter.vt.Feed × entry.vt.Vt) := do
  let (action, next) ← entry.vt.Vt.feed v b
  ok (match action with | .Text => .Text | .Escape => .Escape | .Sequence => .Sequence, next)

abbrev text_filter.core.option.Option.is_none_or {T F : Type} :=
  @entry.core.option.Option.is_none_or T F

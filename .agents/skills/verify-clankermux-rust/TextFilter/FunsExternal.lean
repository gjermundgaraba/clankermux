module
public import Model.FunsExternal
public import TextFilter.Types
public import Charges.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

def text_filter.alloc.string.String.push (s : String) (c : Char) := ok (s.push c)

noncomputable abbrev text_filter.proto.frame.json_char_len := _root_.proto.frame.json_char_len

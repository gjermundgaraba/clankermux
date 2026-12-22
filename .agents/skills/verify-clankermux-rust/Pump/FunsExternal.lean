module
public import Pump.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace pump

abbrev Decoder.next_frame := _root_.proto.frame.FrameDecoder.next_frame
abbrev Decoder.push := _root_.proto.frame.FrameDecoder.push

def route (s : Routes) (f : Frame) : Result (core.result.Result Unit Error × Routes) :=
  ok ((match s.verdict f.header f.payload with
    | none => .Ok ()
    | some e => .Err (.Routed e)),
    {s with attempted := s.attempted ++ [(f.header,f.payload)]})

abbrev Writer.write_all := greeting.Writer.write_all
abbrev Writer.flush := greeting.Writer.flush

def CallsError.shutdown (s : Calls Error) :=
  ok (greeting.written s.shutdown,{s with order := s.order ++ [none]})

def end_routes (s : Calls Error) (e : Error) := ok {s with order := s.order ++ [some e]}

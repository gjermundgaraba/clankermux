module
public import Query.Types
public import Queue.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace query

def Live.push_input (live : Live) (bytes : alloc.vec.Vec Std.U8) (done : Option Ticket)
    (seen : Observed) : Result (Posted × Observed) := do
  let reply ← live.port.push_input bytes done
  ok (reply, {seen with calls := seen.calls ++ [(live.port,bytes,done,reply)]})

def Shades.below (test : Shades) (c : Rgb) := ok (test c.r c.g c.b)

def get (v : Std.U32) := ok v

def encode (f : Encoder) (tag : Std.I32) (capacity : Std.Usize) (buf : Buffer) (n : Std.Usize) :=
  ok (f tag capacity buf n)

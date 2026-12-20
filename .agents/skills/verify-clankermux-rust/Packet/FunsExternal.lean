module
public import Packet.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

def Packed.sumFrom {I : Type _}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (xs : I) (start : Std.Usize) : Result Std.Usize :=
  loop (fun (cursor, acc) => do
    let (x, tail) ← it.next cursor
    match x with
    | none => ok (done acc)
    | some n => do
      let sum ← acc + n
      ok (cont (tail, sum))) (xs, start)

def Packed.Usize.Insts.CoreIterTraitsAccumSumUsize.sum {I : Type _}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (xs : I) : Result Std.Usize :=
  Packed.sumFrom it xs 0#usize

def Packed.core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt := core.fmt.DebugUnit.fmt
abbrev Packed.frame.encode_header := proto.frame.encode_header

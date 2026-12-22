module
public import Outer.Types
public import Recent.FunsExternal
public import Gate.FunsExternal
public import CliLink.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace outer
noncomputable section

def core.iter.traits.iterator.Iterator.any.default {T F : Type}
    (_ : core.iter.traits.iterator.Iterator (List T) T) := @seekValue T F

abbrev core.iter.traits.iterator.Iterator.position.default {T P : Type} :=
  @recent.core.iter.traits.iterator.Iterator.position.default T P

abbrev core.option.Option.and_then {T U F : Type} := @cli_link.core.option.Option.and_then T U F

def std.time.Instant.Insts.CoreOpsArithSubInstantDuration.sub (x y : Nat) := ok (x - y)

def alloc.collections.vec_deque.VecDeque.is_empty {T A : Type}
    (q : alloc.collections.vec_deque.VecDeque T A) := ok q.items.isEmpty

abbrev alloc.collections.vec_deque.VecDeque.remove {T A : Type} :=
  @recent.alloc.collections.vec_deque.VecDeque.remove T A

abbrev alloc.collections.vec_deque.VecDeque.retain {T A F : Type} :=
  @recent.alloc.collections.vec_deque.VecDeque.retain T A F

def SensorScanShape.time (s : Sensor vt.Scan vt.Shape) (i : Std.Usize) := ok (s.time i.val)

def SensorScanShape.shape (s : Sensor vt.Scan vt.Shape) (data : Slice Std.U8) :=
  ok (s.shape data.val)

def SensorScanShape.scan (s : Sensor vt.Scan vt.Shape) (data : Slice Std.U8) (strings : Bool) :=
  ok (s.scan data.val strings)

module
public import Gate.Funs
public import Recent.Funs
public import TextFilter.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace inspect

structure Recent (K V : Type) where
  fetched : alloc.collections.vec_deque.VecDeque (recent.Entry K V) alloc.alloc.Global
  saved : alloc.collections.vec_deque.VecDeque (recent.Entry K V) alloc.alloc.Global
  watch : K → Std.U64 → V → Std.Usize →
    alloc.collections.vec_deque.VecDeque (recent.Entry K V) alloc.alloc.Global → V

structure Screen where
  token : Std.U64
  cols : Std.U16
  rows : Std.U16
  x : Std.U16
  y : Std.U16

abbrev core.io.error.Error := String

structure std.fs.Metadata where
  dev : Std.U64
  ino : Std.U64
  seconds : Std.I64
  nanos : Std.I64
  length : Std.U64

structure std.fs.File where
  stat : core.result.Result std.fs.Metadata core.io.error.Error
  screen : core.result.Result Screen String
  full : core.result.Result Screen String

abbrev std.path.Path := core.result.Result std.fs.File core.io.error.Error
abbrev std.path.PathBuf := std.path.Path

end inspect

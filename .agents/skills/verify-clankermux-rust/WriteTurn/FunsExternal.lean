module
public import WriteTurn.Types
public import Model.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

structure pty_writer.core.ops.function.FnOnce (F A B : Type) where
  call_once : F → A → Result (B × A)

def pty_writer.alloc.vec.Vec.pop {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?, .from v.val.dropLast (by simp; scalar_tac))

def pty_writer.Guard.ready (g : pty_writer.Guard) := ok (match g.step with | .Closed => true | _ => false)

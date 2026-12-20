module
public import Recent.Types
public import Model.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

namespace recent

def std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault.default {T : Type}
    (d : core.default.Default T) : Result (std.sync.poison.mutex.Mutex T) := d.default

abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :=
  @entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch T

def alloc.sync.Arc.new {T : Type} (value : T) : Result (alloc.sync.Arc T) := ok value

def alloc.sync.Arc.Insts.CoreCloneClone.clone {T A : Type}
    (_ : core.alloc.AllocatorClone A) (value : alloc.sync.Arc T) := ok value

open alloc.collections.vec_deque

def alloc.collections.vec_deque.VecDeque.remove {T A : Type} (q : VecDeque T A) (i : Std.Usize) :
    Result (Option T × VecDeque T A) :=
  ok (q.items[i.val]?, { q with items := q.items.eraseIdx i.val })

def alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index {T A : Type} (q : VecDeque T A)
    (i : Std.Usize) : Result T :=
  match q.items[i.val]? with
  | none => fail .panic
  | some e => ok e

def keep {T F : Type} (p : core.ops.function.FnMut F T Bool) :
    List T → F → Result (List T)
  | [], _ => ok []
  | x :: xs, f => do
    let (yes, f') ← p.call_mut f x
    let rest ← keep p xs f'
    ok (if yes then x :: rest else rest)

def alloc.collections.vec_deque.VecDeque.retain {T A F : Type} (p : core.ops.function.FnMut F T Bool)
    (q : VecDeque T A) (f : F) : Result (VecDeque T A) := do
  let items ← keep p q.items f
  ok { q with items }

open core.iter.traits.iterator

def locate {T P : Type} (p : core.ops.function.FnMut P T Bool) :
    List T → P → Result (Option Nat × List T)
  | [], _ => ok (none, [])
  | x :: xs, f => do
    let (yes, f') ← p.call_mut f x
    if yes then ok (some 0, xs) else
      let (idx, rest) ← locate p xs f'
      ok (idx.map (· + 1), rest)

def core.iter.traits.iterator.Iterator.position.default {T P : Type} (_ : Iterator (List T) T)
    (p : core.ops.function.FnMut P T Bool) (xs : List T) (f : P) :
    Result (Option Std.Usize × List T) := do
  let (idx, rest) ← locate p xs f
  match idx with
  | none => ok (none, rest)
  | some n =>
    let i ← UScalar.tryMk .Usize n
    ok (some i, rest)

end recent

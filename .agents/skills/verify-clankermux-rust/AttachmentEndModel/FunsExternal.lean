module
public import AttachmentEndModel.Types
public import SnapshotTransfer.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

namespace closing

def Str.Insts.CoreFmtDisplay.fmt (_ : Str) := core.fmt.DebugUnit.fmt ()

def alloc.string.ToString.Blanket.to_string (_ : core.fmt.Display Str) (s : Str) := ok (decodeStr s)
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) := ok (decodeStr s)

def core.sync.atomic.AtomicBoolAlign1U8.load (b : Bool) (_ : core.sync.atomic.Ordering) := ok b

def alloc.sync.Weak.upgrade {T A : Type} (_ : core.alloc.AllocatorClone A) (p : Option T) := ok p

def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T : Type} (_ : Type) (v : alloc.vec.Vec T) := core.slice.Slice.iter (alloc.vec.Vec.deref v)

def scanAll {T F : Type} (f : core.ops.function.FnMut F T Bool) :
    List T → Nat → F → Result (Bool × Nat)
  | [], n, _ => ok (true, n)
  | x :: xs, n, p => do
    let (b, p') ← f.call_mut p x
    if b then scanAll f xs (n+1) p' else ok (false, n+1)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    {T F : Type} (f : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (p : F) : Result (Bool × core.slice.iter.Iter T) := do
  let (b, n) ← scanAll f (it.slice.val.drop it.i) it.i p
  ok (b, {it with i := n})

def core.char.methods.Char.is_control (c : Char) :=
  ok (decide (c.toNat ≤ 31 ∨ (126 < c.toNat ∧ c.toNat ≤ 159)))

def core.str.Str.chars (s : Str) := ok (decodeStr s).toList

def core.iter.traits.iterator.IteratorChars :
    core.iter.traits.iterator.Iterator (List Char) Char :=
  {next := fun xs => ok (xs.head?, xs.tail)}

noncomputable def collectChars {I : Type}
    (it : core.iter.traits.iterator.Iterator I Char) (i : I) : Result (List Char) := do
  let (o, next) ← it.next i
  match o with
  | none => ok []
  | some c =>
    let rest ← collectChars it next
    ok (c :: rest)
partial_fixpoint

noncomputable def alloc.string.String.Insts.CoreIterTraitsCollectFromIteratorChar.from_iter
    {I J : Type} (it : core.iter.traits.collect.IntoIterator I Char J) (x : I) : Result String := do
  let start ← it.into_iter x
  let cs ← collectChars it.iteratorInst start
  ok (String.ofList cs)

end closing

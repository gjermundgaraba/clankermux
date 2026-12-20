module
public import Library
public import Status.Types
@[expose] public section
open Aeneas Aeneas.Std Result statuscheck
noncomputable section

def alloc.string.String.Insts.CoreCmpOrd.cmp (a b : String) := ok (compare a b)
def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp (a b : String) :=
  ok (some (compare a b))

namespace alloc.collections.btree.map

def BTreeMapKVGlobal.Insts.CoreDefaultDefault.default (K V : Type) :
    Result (BTreeMap K V alloc.alloc.Global) := ok []

def BTreeMap.insert {K V A : Type} (alloc : core.alloc.AllocatorClone A) (ord : core.cmp.Ord K)
    (m : BTreeMap K V A) (k : K) (v : V) : Result (Option V × BTreeMap K V A) := do
  match m with
  | [] => ok (none, [(k, v)])
  | (a, b) :: rest =>
    let o ← ord.cmp k a
    match o with
    | .lt => ok (none, (k, v) :: m)
    | .eq => ok (some b, (a, v) :: rest)
    | .gt =>
      let (old, tail) ← BTreeMap.insert alloc ord rest k v
      ok (old, (a, b) :: tail)

def IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next {K V : Type}
    (m : IterMut K V) : Result (Option (K × V) × IterMut K V ×
      (IterMut K V → Option (K × V) → IterMut K V)) :=
  match m with
  | [] => ok (none, [], fun rest _ => rest)
  | (k, v) :: xs =>
    ok (some (k, v), xs, fun rest cell => (k, (cell.map Prod.snd).getD v) :: rest)

end alloc.collections.btree.map

def MutABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKMutAVIterMut.into_iter
    {K V A : Type} (_ : core.alloc.AllocatorClone A) (m : alloc.collections.btree.map.BTreeMap K V A) :=
  ok (m, fun t : List (K × V) => t)

def statuscheck.Session.announce (s : Session) : Result Session := do
  let calls ← s.calls.push (s.records, s.events)
  ok {s with calls}

open core.ops.function core.iter.traits.iterator

def alloc.string.String.is_empty (s : String) := ok s.isEmpty

namespace alloc.collections.btree.map

def BTreeMap.values {K V A : Type} (_ : core.alloc.AllocatorClone A)
    (m : BTreeMap K V A) : Result (Values K V) := ok (m.map Prod.snd)

def Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next {K V : Type} (xs : Values K V) :
    Result (Option V × Values K V) := ok (xs.head?, xs.tail)

end alloc.collections.btree.map

namespace WithKey

def decorate {F T B : Type} (key : FnMut F T B) : List T → F → Result (List (T × B))
  | [], _ => ok []
  | t :: ts, f => do
    let (b, next) ← key.call_mut f t
    let rest ← decorate key ts next
    ok ((t, b) :: rest)

def least {T B : Type} (ord : core.cmp.Ord B) : List (T × B) → Result (Option (T × B))
  | [] => ok none
  | x :: xs => do
    let winner ← least ord xs
    match winner with
    | none => ok (some x)
    | some y =>
      let cmp ← ord.cmp x.2 y.2
      ok (some (if cmp = .gt then y else x))

end WithKey

@[trait_default]
def core.iter.traits.iterator.Iterator.min_by_key.default {I B F T : Type}
    (it : Iterator I T) (ord : core.cmp.Ord B) (key : FnMut F T B) (xs : I) (f : F) :
    Result (Option T) := do
  let values ← alloc.vec.FromIteratorVec.iterToList it xs []
  let keys ← WithKey.decorate key values f
  let picked ← WithKey.least ord keys
  ok (picked.map Prod.fst)

@[trait_default]
def core.iter.traits.iterator.Iterator.filter_map.default
    {I F T B : Type} (_ : Iterator I T) (_ : FnMut F T (Option B)) (it : I) (p : F) := ok (it, p)

def core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
    {B : Type _} {I : Type _} {F : Type _} {T : Type _}
    (it : Iterator I T) (test : FnMut F T (Option B)) (f : I × F) : Result (Option B × I × F) := do
  let (head, rest) ← it.next f.1
  match head with
  | none => ok (none, rest, f.2)
  | some x =>
    let (o, p) ← test.call_mut f.2 x
    match o with
    | some y => ok (some y, rest, p)
    | none => core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next it test (rest, p)
partial_fixpoint

def Bool.Insts.CoreCmpPartialEqBool.ne (a b : Bool) := ok (a != b)

namespace core.cmp.Reverse.Insts
variable {T : Type _}
def CoreCmpPartialEqReverse.eq (cmp : core.cmp.PartialEq T T) (x y : T) := cmp.eq x y
def CoreCmpPartialOrdReverse.partial_cmp (cmp : core.cmp.PartialOrd T T) (x y : T) :=
  cmp.partial_cmp y x
set_option linter.dupNamespace false in
def CoreCmpOrd.cmp (cmp : core.cmp.Ord T) (x y : T) := cmp.cmp y x
end core.cmp.Reverse.Insts

namespace TupleVUT.Insts
variable {A : Type _} {B : Type _} {C : Type _}

def CoreCmpPartialEqTupleVUT.eq (a : core.cmp.PartialEq A A) (b : core.cmp.PartialEq B B)
    (c : core.cmp.PartialEq C C) (x y : A × B × C) : Result Bool := do
  let same ← a.eq x.1 y.1
  if same then do
    let second ← b.eq x.2.1 y.2.1
    if second then c.eq x.2.2 y.2.2 else ok false
  else ok false

def CoreCmpPartialEqTupleVUT.ne (a : core.cmp.PartialEq A A) (b : core.cmp.PartialEq B B)
    (c : core.cmp.PartialEq C C) (x y : A × B × C) : Result Bool := do
  let same ← CoreCmpPartialEqTupleVUT.eq a b c x y
  ok (!same)

def CoreCmpPartialOrdTupleVUT.partial_cmp (a : core.cmp.PartialOrd A A) (b : core.cmp.PartialOrd B B)
    (c : core.cmp.PartialOrd C C) (x y : A × B × C) : Result (Option Ordering) := do
  let i ← a.partial_cmp x.1 y.1
  if i != some .eq then ok i else do
    let j ← b.partial_cmp x.2.1 y.2.1
    if j != some .eq then ok j else c.partial_cmp x.2.2 y.2.2

def CoreCmpOrd.cmp (a : core.cmp.Ord A) (b : core.cmp.Ord B) (c : core.cmp.Ord C)
    (x y : A × B × C) : Result Ordering := do
  let i ← a.cmp x.1 y.1
  if i != .eq then ok i else do
    let j ← b.cmp x.2.1 y.2.1
    if j != .eq then ok j else c.cmp x.2.2 y.2.2

end TupleVUT.Insts


def alloc.collections.btree.map.BTreeMap.get {K V A Q : Type} (a : core.alloc.AllocatorClone A)
    (borrow : core.borrow.Borrow K Q) (kord : core.cmp.Ord K) (ord : core.cmp.Ord Q)
    (rows : alloc.collections.btree.map.BTreeMap K V A) (id : Q) : Result (Option V) := do
  match rows with
  | [] => ok none
  | (key, val) :: rest =>
    let k ← borrow.borrow key
    let same ← ord.cmp k id
    if same == .eq then ok (some val) else
      alloc.collections.btree.map.BTreeMap.get a borrow kord ord rest id

open Classical in
def alloc.slice.Slice.sort_by_key {T K F : Type} (key : FnMut F T K)
    (ord : core.cmp.Ord K) (xs : Slice T) (f : F) : Result (Slice T) := do
  let keys ← WithKey.decorate key xs.val f
  if ∀ x y, ∃ c, ord.cmp x y = ok c then
    let le := fun (x y : T × K) => decide (ord.cmp x.2 y.2 ≠ ok .gt)
    let sorted := (keys.mergeSort le).map Prod.fst
    if h : sorted.length ≤ Std.Usize.max then ok (.from sorted h) else fail .panic
  else fail .panic

def statuscheck.slashes (id : String) :=
  UScalar.tryMk .Usize (id.toList.count '/')

def statuscheck.slash (id : String) :=
  ok (((id.toList.reverse.dropWhile (· != '/')).tail?).map (String.ofList ∘ List.reverse))

namespace alloc.collections.btree.map
variable {K V A : Type}

def BTreeMap.iter (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) : Result (Iter K V) :=
  ok m

def Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (m : Iter K V) :=
  ok (m.head?, m.tail)

def BTreeMap.keys (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) : Result (Keys K V) :=
  ok (m.map Prod.fst)

def Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next (m : Keys K V) :=
  ok (m.head?, m.tail)

def BTreeMap.len (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) :=
  UScalar.tryMk .Usize m.length

def BTreeMap.remove {Q : Type} (a : core.alloc.AllocatorClone A) (b : core.borrow.Borrow K Q)
    (keys : core.cmp.Ord K) (ord : core.cmp.Ord Q) (m : BTreeMap K V A) (id : Q) :
    Result (Option V × BTreeMap K V A) := do
  match m with
  | [] => ok (none, [])
  | (k, v) :: xs =>
    let q ← b.borrow k
    let cmp ← ord.cmp q id
    if cmp = .eq then ok (some v, xs)
    else
      let (old, rest) ← BTreeMap.remove a b keys ord xs id
      ok (old, (k, v) :: rest)

end alloc.collections.btree.map

def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T : Type}
    (_ : Type) (xs : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  ok ⟨xs.deref, 0⟩

def core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T : Type} (o : Option T) : Result (core.option.IntoIter T) := ok o

def core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type}
    (o : core.option.IntoIter T) : Result (Option T × core.option.IntoIter T) := ok (o, none)

def alloc.collections.btree.map.BTreeMap.contains_key {K V A Q : Type} (a : core.alloc.AllocatorClone A)
    (borrow : core.borrow.Borrow K Q) (kord : core.cmp.Ord K) (ord : core.cmp.Ord Q)
    (rows : alloc.collections.btree.map.BTreeMap K V A) (id : Q) : Result Bool := do
  let v ← alloc.collections.btree.map.BTreeMap.get a borrow kord ord rows id
  ok v.isSome

def statuscheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  ok (String.fromUTF8Lossy ⟨((s : Slice Std.U8).val.map fun b => UInt8.ofNat b.val).toArray⟩)

def statuscheck.starts (id root : String) (separator : Str) : Result Bool := do
  let sep ← statuscheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from separator
  ok ((root.toList ++ sep.toList).isPrefixOf id.toList)

def Str.Insts.AllocBorrowToOwnedString.to_owned := alloc.string.String.Insts.CoreConvertFromShared0Str.from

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

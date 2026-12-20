module
public import IdentityModel.Types
public import Life.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std
noncomputable section

namespace identity

def alloc.collections.btree.map.BTreeMap.insert {V A : Type} (a : core.alloc.AllocatorClone A) :=
  lifecycle.alloc.collections.btree.map.BTreeMap.insert (V := V) (A := A) ⟨a.cloneCloneInst⟩

def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp :=
  lifecycle.alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp

def alloc.string.String.Insts.CoreCmpOrd.cmp :=
  lifecycle.alloc.string.String.Insts.CoreCmpOrd.cmp

end identity

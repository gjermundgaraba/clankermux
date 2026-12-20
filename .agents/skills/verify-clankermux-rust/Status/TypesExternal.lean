module
public import Model.Types
public import Held.Types
public import Drain.Types
@[expose] public section

namespace alloc.collections.btree.map

abbrev BTreeMap (K V _A : Type) := List (K × V)
abbrev IterMut (K V : Type) := List (K × V)

end alloc.collections.btree.map

abbrev alloc.collections.btree.map.Values (_K V : Type) := List V
abbrev core.iter.adapters.filter_map.FilterMap (I F : Type) := I × F

abbrev alloc.collections.btree.map.Iter (K V : Type) := List (K × V)
abbrev alloc.collections.btree.map.Keys (K _V : Type) := List K

abbrev core.option.IntoIter (T : Type) := Option T

module
public import Model.Types
public import Held.Types
public import Drain.Types
@[expose] public section

namespace alloc.collections.btree.map

abbrev IterMut (K V : Type) := List (K × V)

end alloc.collections.btree.map

abbrev core.iter.adapters.filter_map.FilterMap (I F : Type) := I × F

abbrev alloc.collections.btree.map.Iter (K V : Type) := List (K × V)
abbrev alloc.collections.btree.map.Keys (K _V : Type) := List K

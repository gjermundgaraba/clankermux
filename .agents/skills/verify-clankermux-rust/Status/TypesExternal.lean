module
public import Model.Types
public import Held.Types
public import Drain.Types
@[expose] public section

namespace alloc.collections.btree.map

abbrev BTreeMap (K V _A : Type) := List (K × V)
abbrev IterMut (K V : Type) := List (K × V)

end alloc.collections.btree.map

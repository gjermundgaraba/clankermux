module
public import SnapshotTransfer.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace lifecycle

abbrev alloc.collections.btree.map.BTreeMap (_ : Type) (V : Type) (_ : Type) := Str → Option V

abbrev Stream := entry.stream.Stream

structure tempfile.NamedTempFile where
  key : Std.U64
  disabled : Bool

abbrev Trace := List

end lifecycle

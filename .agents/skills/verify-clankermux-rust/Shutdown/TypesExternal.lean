module
public import Launch.Types
@[expose] public section
open Aeneas

namespace shutdown

abbrev alloc.collections.linked_list.LinkedList (T : Type) (_ : Type) := List T

structure Session where
  session : lifecycle.Session
  pgid : Std.U64
  slave : Std.U64

end shutdown

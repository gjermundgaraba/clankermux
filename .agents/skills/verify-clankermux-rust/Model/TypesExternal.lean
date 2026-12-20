module
public import Library
public import Wire.Types
@[expose] public section
namespace alloc.collections.vec_deque
abbrev iter.Iter (T : Type) := List T
structure VecDeque (T A : Type) where
  items : List T
  splitAt : Nat
end alloc.collections.vec_deque

abbrev core.iter.adapters.peekable.Peekable (I _ : Type) := I

set_option linter.dupNamespace false in
abbrev regex.regex.bytes.Match := Aeneas.Std.Usize × Aeneas.Std.Usize
set_option linter.dupNamespace false in
abbrev regex.regex.bytes.Regex := List UInt8 → Nat → Option regex.regex.bytes.Match

abbrev core.str.error.Utf8Error := Unit

def alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    {T : Type} (xs : List T) := Aeneas.Std.Result.ok (xs.head?, xs.tail)

abbrev pages.Codec (T : Type) := T → List Aeneas.Std.U8

abbrev core.iter.adapters.filter.Filter (I P : Type) := I × P

abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev alloc.collections.btree.map.Values (_K V : Type) := List V
abbrev core.option.IntoIter (T : Type) := Option T
abbrev core.array.iter.IntoIter (T : Type) (_ : Aeneas.Std.Usize) := List T
abbrev core.iter.adapters.flatten.Flatten (_ _ T _ : Type) := List T
abbrev tokio.sync.notify.Notify := Nat
abbrev tokio.sync.notify.OwnedNotified := Nat
abbrev entry.tokio.time.instant.Instant := Int

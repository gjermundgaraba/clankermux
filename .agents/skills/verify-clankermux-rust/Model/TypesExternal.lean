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

abbrev alloc.sync.Arc (T : Type) := T

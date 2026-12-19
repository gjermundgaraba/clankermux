module
public import Library
public import Plain.Types
@[expose] public section
open Aeneas Aeneas.Std Result

class ByteWidth (T : Type) where
  bytes : Std.Usize

instance : ByteWidth Std.U16 := ⟨2#usize⟩
instance : ByteWidth Std.U32 := ⟨4#usize⟩

def core.mem.size_of (T : Type) [ByteWidth T] : Result Std.Usize :=
  ok (ByteWidth.bytes T)

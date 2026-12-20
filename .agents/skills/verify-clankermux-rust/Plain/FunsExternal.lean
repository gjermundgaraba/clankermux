module
public import Library
public import Plain.Types
@[expose] public section
open Aeneas Aeneas.Std Result

instance : ByteWidth Std.U16 := ⟨ok 2#usize⟩
instance : ByteWidth Std.U32 := ⟨ok 4#usize⟩

module
public import Library
public import Plain.Types
public import Wire.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

instance : ByteWidth Std.U16 := ⟨ok 2#usize⟩
instance : ByteWidth Std.U32 := ⟨ok 4#usize⟩

def snapshot.alloc.vec.Vec.drain {T : Type} (A : Type) {R : Type}
    (bounds : snapshot.core.ops.range.RangeBounds R Std.Usize) (v : alloc.vec.Vec T) (r : R) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) :=
  _root_.alloc.vec.Vec.drain A ⟨bounds.start_bound, bounds.end_bound⟩ v r

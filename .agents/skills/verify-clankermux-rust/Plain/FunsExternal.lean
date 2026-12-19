module
public import Plain.Types
@[expose] public section
open Aeneas Aeneas.Std Result

class ByteWidth (T : Type) where
  bytes : Std.Usize

instance : ByteWidth Std.U16 := ⟨2#usize⟩
instance : ByteWidth Std.U32 := ⟨4#usize⟩

def core.mem.size_of (T : Type) [ByteWidth T] : Result Std.Usize :=
  ok (ByteWidth.bytes T)

def core.ops.range.RangeInclusive.contains {I U : Type} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I U) (hi : core.cmp.PartialOrd U I)
    (r : core.ops.range.RangeInclusive I) (v : U) : Result Bool := do
  if r.exhausted then ok false
  else
    let lower ← lo.le r.start v
    if lower then hi.le v r.end else ok false

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) (_ : Option Never) : Result (Option T) := ok none

module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

def core.ops.range.RangeInclusive.contains {I U : Type} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I U) (hi : core.cmp.PartialOrd U I)
    (r : core.ops.range.RangeInclusive I) (v : U) : Result Bool := do
  if r.exhausted then ok false
  else
    let lower ← lo.le r.start v
    if lower then hi.le v r.end else ok false

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) (_ : Option Never) : Result (Option T) := ok none

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :=
  core.num.tryFromUScalar .Usize i

def alloc.string.String.new : Result String := ok ""
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String := ok s

module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

abbrev core.time.Duration := Nat

def core.time.Duration.from_millis (n : Std.U64) : Result core.time.Duration :=
  ok (1000000 * n.val)

def core.time.Duration.from_secs (n : Std.U64) : Result core.time.Duration :=
  ok (1000000000 * n.val)

def core.ops.range.RangeInclusive.contains {I U : Type} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I U) (hi : core.cmp.PartialOrd U I)
    (r : core.ops.range.RangeInclusive I) (v : U) : Result Bool := do
  if r.exhausted then ok false
  else
    let lower ← lo.le r.start v
    if lower then hi.le v r.end else ok false

def core.option.Option.as_ref {T : Type} (x : Option T) := ok x
def core.option.Option.as_mut {T : Type} (x : Option T) := ok (x, id (α := Option T))

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) (_ : Option Never) : Result (Option T) := ok none

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :=
  core.num.tryFromUScalar .Usize i

def core.option.Option.Insts.CoreCmpPartialEqOption.eq
    {T : Type _} (cmp : core.cmp.PartialEq T T) :
    Option T → Option T → Result Bool
  | none, none => ok true
  | some x, some y => cmp.eq x y
  | _, _ => ok false

def alloc.string.String.new : Result String := ok ""
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String := ok s

def alloc.string.String.as_str (s : String) : Result Str :=
  if h : s.toByteArray.size ≤ Std.U32.max then ok (toStr s h) else fail .maximumSizeExceeded
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref := alloc.string.String.as_str
def Str.Insts.CoreCmpPartialEqStr.eq (x y : Str) := ok (decide (x = y))

namespace RustString

theorem bytes (b : ByteArray) : b.toList = b.data.toList := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r h ih =>
      rw [ih, List.drop_eq_getElem_cons (by simpa using h : i < b.data.toList.length)]
      have he : b.get! i = b.data[i] := by
        exact getElem!_pos b.data i (by simpa using h)
      simp [he]
    | case2 i r h =>
      rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h : b.data.toList.length ≤ i)]
      simp
  exact (loop 0 []).trans (by simp)

theorem toStr_inj {x y : String} {hx hy} :
    toStr x hx = toStr y hy ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have v := congrArg (fun t : Str => (Slice.val t).map (fun b => UInt8.ofNat b.val)) h
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp only [toStr, bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def] at v
  change List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ =
    List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ at v
  simpa using v

end RustString

def core.result.Result.is_err {T E : Type} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

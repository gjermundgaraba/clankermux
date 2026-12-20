module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

abbrev tokio.sync.oneshot.Sender (_ : Type) := Nat
abbrev tokio.sync.oneshot.Receiver (_ : Type) := Nat

abbrev core.time.Duration := Nat
abbrev std.time.Instant := Nat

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

def core.option.Option.or_else {T F : Type} (k : core.ops.function.FnOnce F Unit (Option T))
    (x : Option T) (f : F) : Result (Option T) :=
  match x with
  | some _ => ok x
  | none => k.call_once f ()

def core.option.Option.ok_or_else {T E F : Type} (f : core.ops.function.FnOnce F Unit E)
    (x : Option T) (err : F) : Result (core.result.Result T E) := do
  match x with
  | none => let e ← f.call_once err (); ok (.Err e)
  | some v => ok (.Ok v)

def core.option.Option.unwrap_or_else {T F : Type} (fallback : core.ops.function.FnOnce F Unit T)
    (x : Option T) (f : F) : Result T :=
  match x with
  | some v => ok v
  | none => fallback.call_once f ()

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

def core.str.Str.len (s : Str) := ok (Slice.len s)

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

class ByteWidth (T : Type) where
  bytes : Result Std.Usize

def core.mem.size_of (T : Type) [ByteWidth T] : Result Std.Usize :=
  ByteWidth.bytes T

def core.result.Result.is_err {T E : Type} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

def core.mem.take {T : Type} (d : core.default.Default T) (x : T) := do
  let y ← d.default
  ok (x, y)

def Aeneas.Std.alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

def core.result.Result.ok {T E : Type} : core.result.Result T E → Result (Option T)
  | .Ok t => Aeneas.Std.Result.ok (some t)
  | .Err _ => Aeneas.Std.Result.ok none

def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type _} (x : T) : Result T := ok x

def Slice.Insts.AllocSliceConcatTVec.concat {T V : Type _} (clone : core.clone.Clone T)
    (borrow : core.borrow.Borrow V (Slice T)) (parts : Slice V) :
    Result (alloc.vec.Vec T) := do
  let slices ← parts.val.mapM borrow.borrow
  let copied ← List.clone clone.clone (slices.flatMap Slice.val)
  let bytes := copied.val
  if h : bytes.length ≤ Std.Usize.max then ok (alloc.vec.Vec.from bytes h)
  else fail .maximumSizeExceeded

theorem specResult {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ x, r = ok x ∧ p x := by
  cases r <;> simp_all

theorem cloneBytes (xs : List Std.U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) xs = ok ⟨xs, rfl⟩ := by
  obtain ⟨copy, clone, same, _⟩ := specResult
    (List.clone_spec (clone := liftFun1 core.clone.impls.CloneU8.clone) (l := xs) (by intros; rfl))
  rw [clone]; exact congrArg ok (Subtype.ext same)

open ControlFlow in
def Usize.sumFrom {I : Type _}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (xs : I) (start : Std.Usize) : Result Std.Usize :=
  loop (fun (cursor, acc) => do
    let (x, tail) ← it.next cursor
    match x with
    | none => ok (done acc)
    | some n => do
      let sum ← acc + n
      ok (cont (tail, sum))) (xs, start)

def Usize.Insts.CoreIterTraitsAccumSumUsize.sum {I : Type _}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (xs : I) : Result Std.Usize :=
  Usize.sumFrom it xs 0#usize

def alloc.string.String.Insts.CoreCmpPartialEqString.eq (x y : String) := ok (x == y)

noncomputable section
open core.ops.function core.iter.traits.iterator

def core.option.OptionOption.flatten {T : Type} (x : Option (Option T)) := ok x.join

def core.iter.traits.iterator.Iterator.map.default {I : Type _} {T : Type _} {F : Type _} {B : Type _}
    (_ : Iterator I T) (_ : FnMut F T B) (i : I) (f : F) :
    Result (core.iter.adapters.map.Map I F) := ok ⟨i, f⟩

def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {I : Type _} {T : Type _} {F : Type _} {B : Type _}
    (it : Iterator I T) (p : FnMut F T B) (m : core.iter.adapters.map.Map I F) :
    Result (Option B × core.iter.adapters.map.Map I F) := do
  let (x, i) ← it.next m.iter
  match x with
  | none => ok (none, ⟨i, m.f⟩)
  | some x =>
    let (y, f) ← p.call_mut m.f x
    ok (some y, ⟨i, f⟩)

@[trait_default]
def core.iter.traits.iterator.Iterator.filter.default {I : Type _} {P : Type _} {T : Type _}
    (_ : Iterator I T) (_ : FnMut P T Bool) (it : I) (p : P) := ok (it, p)

def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next {I : Type _} {P : Type _} {T : Type _}
    (it : Iterator I T) (test : FnMut P T Bool) (f : I × P) : Result (Option T × I × P) := do
  let (head, rest) ← it.next f.1
  match head with
  | none => ok (none, rest, f.2)
  | some x =>
    let (keep, p) ← test.call_mut f.2 x
    if keep then ok (some x, rest, p) else
      core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it test (rest, p)
partial_fixpoint

abbrev std.sync.poison.mutex.Mutex (T : Type) := T
abbrev std.sync.poison.mutex.MutexGuard (T : Type) := T
abbrev std.sync.poison.PoisonError (_ : Type) := Unit
abbrev core.sync.atomic.private.Align1 (T : Type) := T
abbrev core.sync.atomic.Atomic (T _ : Type) := T
abbrev alloc.sync.Arc (T : Type) := T

def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_ : Type) (s : T) := ok s

def std.sync.poison.mutex.Mutex.lock {T : Type} (x : T) : Result (core.result.Result T Unit) :=
  ok (.Ok x)
def std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref {T : Type} (x : T) := ok x
def std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt := core.fmt.DebugUnit.fmt

def alloc.sync.Arc.Insts.CoreCloneClone.clone {T A : Type}
    (_ : A) (value : alloc.sync.Arc T) := ok value

def core.iter.traits.iterator.Iterator.find.default {I P T : Type}
    (d : core.iter.traits.iterator.Iterator I T)
    (p : core.ops.function.FnMut P T Bool)
    (it : I) (f : P) : Result (Option T × I) := do
  let (x, rest) ← d.next it
  match x with
  | none => ok (none, rest)
  | some x =>
    let (hit, f') ← p.call_mut f x
    if hit then ok (some x, rest) else
      core.iter.traits.iterator.Iterator.find.default d p rest f'
partial_fixpoint

def core.option.Option.map_or_else {T U D F : Type}
    (cd : core.ops.function.FnOnce D Unit U) (cf : core.ops.function.FnOnce F T U)
    (o : Option T) (d : D) (f : F) := match o with
  | some v => cf.call_once f v
  | none => cd.call_once d ()

def core.result.Result.is_ok_and {T E F : Type} (k : core.ops.function.FnOnce F T Bool)
    (r : core.result.Result T E) (f : F) : Result Bool :=
  match r with
  | .Ok y => k.call_once f y
  | .Err _ => Aeneas.Std.Result.ok false

def alloc.vec.Vec.truncate {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take n.val) (by simp))

def core.result.Result.map_or {T E U F : Type} (op : core.ops.function.FnOnce F T U)
    (r : core.result.Result T E) (d : U) (f : F) : Result U :=
  match r with
  | .Ok t => op.call_once f t
  | .Err _ => Aeneas.Std.Result.ok d

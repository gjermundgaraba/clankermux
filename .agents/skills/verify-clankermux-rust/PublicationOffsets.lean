import PublicationEffects
import V2.PublicationOffsets

open Aeneas Aeneas.Std Result entry entry.journal.publication
open alloc.vec.into_iter core.iter core.iter.traits.iterator core.iter.adapters

namespace Publication.Offsets
open IteratorProof

abbrev Item := Std.U64 × Notice

def view (x : Item) := (x.1.val, x.2)

private theorem byteEq (b : Option Std.U8) (v : Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) b (some v) =
      ok (b.map UScalar.val == some v.val) := by
  cases b with
  | none => rfl
  | some byte =>
    change ok (decide (byte = v)) = _
    simp; apply Bool.eq_iff_iff.mpr; simp; scalar_tac

def mapped := map.Map.Insts.CoreIterTraitsIteratorIterator
  (IteratorVecIntoIter Item)
  resume.closure.Insts.CoreOpsFunctionFnMutTuplePairU64NoticePairU64Notice

theorem drainMap (xs : It) (shift : Std.U64)
    (room : ∀ x ∈ xs.val, x.1.val + shift.val ≤ UScalar.max .U64) :
    ∃ ys, drainItems mapped ⟨xs, shift⟩ = ok ys ∧
      ys.map view = xs.val.map (fun x => (x.1.val + shift.val, x.2)) := by
  rw [drainItems.eq_1]
  cases h : xs.val with
  | nil =>
    simp [mapped, map.Map.Insts.CoreIterTraitsIteratorIterator.next, nextEmpty xs h]
  | cons x more =>
    obtain ⟨a, b⟩ := x
    have fits : more.length ≤ Std.Usize.max := by
      have bound : xs.val.length ≤ Std.Usize.max := (show alloc.vec.Vec Item from xs).slice.property
      rw [h] at bound; simp at bound; omega
    obtain ⟨n, sum, eq⟩ := specResult (UScalar.add_spec (x := (a : Std.U64)) (y := shift)
      (room (a,b) (by simp [h])))
    obtain ⟨ys, drain, items⟩ := drainMap (iterOf more fits) shift
      (by simpa [h, iterOf] using (show ∀ y ∈ more, y.1.val + shift.val ≤ UScalar.max .U64 from
          fun y hy => room y (by simp [h, hy])))
    refine ⟨(n, b) :: ys, ?_, by simp [view, eq, items, iterOf]⟩
    simp [mapped, map.Map.Insts.CoreIterTraitsIteratorIterator.next, nextSome xs h fits,
      resume.closure.Insts.CoreOpsFunctionFnMutTuplePairU64NoticePairU64Notice.call_mut, sum]
    unfold mapped at drain
    rw [drain, bind_ok]
termination_by xs.val.length
decreasing_by simp [iterOf, h]

def before := take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
  (IteratorSliceIter Item)
  hold.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU64NoticeBool

theorem drainPrefix (s : Slice Item) (i : Nat) (limit : Std.U64) :
    drainItems before ⟨⟨s, i⟩, false, limit⟩ =
      ok ((s.val.drop i).takeWhile (·.1 != limit)) := by
  rw [drainItems.eq_1]
  by_cases lt : i < s.val.length
  · have found : core.slice.iter.IteratorSliceIter.next (⟨s, i⟩ : core.slice.iter.Iter Item) =
        ok (some s.val[i], ⟨s, i+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show i < s.len from lt)]
      rfl
    obtain ⟨off, n, hd⟩ := (show ∃ x y, s.val[i] = (x, y) from ⟨_, _, rfl⟩)
    rw [List.drop_eq_getElem_cons lt]
    have ih := drainPrefix s (i+1) limit
    unfold before at ih
    by_cases neq : off = limit <;>
      simp [before, take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next, found, hd, ih, neq,
        hold.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU64NoticeBool.call_mut]
  ·
    simp [before, take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next, lt, List.drop_eq_nil_of_le (Nat.le_of_not_gt lt)]
termination_by s.val.length - i

theorem resumed (b : Buffer) (bytes : Slice Std.U8)
    (room : ∀ x ∈ b.held.val, x.1.val + 1 ≤ UScalar.max .U64)
    (fits : b.notices.val.length + b.held.val.length ≤ Std.Usize.max) :
    ∃ out, resume b bytes = ok out ∧ out.held.val = [] ∧
      out.notices.val.map view =
        b.notices.val.map view ++ V2.Publication.resume (bytes.val.map UScalar.val) (b.held.val.map view) := by
  let shift := core.convert.num.FromU64Bool.from (bytes.val.head?.map UScalar.val == some 92)
  let it : It := b.held
  have small : shift.val ≤ 1 := by simp [shift, core.convert.num.FromU64Bool.from]; split <;> simp
  obtain ⟨ys, drained, items⟩ := drainMap it shift (by
    intro x hx
    have h := room x hx
    omega)
  have bound : (b.notices.val ++ ys).length ≤ Std.Usize.max := by
    have len := congrArg List.length items
    simp [it] at len
    simp [len, fits]
  have init : alloc.vec.IntoIteratorVec.into_iter b.held = ok it := rfl
  unfold mapped at drained
  simp [resume, lift, core.slice.Slice.first, byteEq, core.mem.take, init,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, Iterator.map.default,
    entry.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  simp at bound
  rw [drained]
  simp [bound, items, V2.Publication.resume, it, shift, view, Function.comp_def,
    core.convert.num.FromU64Bool.from]
  split <;> simp

private theorem parts {T : Type} (xs : List T) (p : T → Bool) :
    let k := (xs.takeWhile p).length
    xs.take k = xs.takeWhile p ∧ xs.drop k = xs.dropWhile p := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem held (b : Buffer) (bytes : Slice Std.U8) (base : Std.U64)
    (empty : b.held.val = []) (room : base.val + bytes.val.length ≤ UScalar.max .U64) :
    ∃ out, hold b base bytes = ok out ∧
      (out.notices.val.map view, out.held.val.map view) =
       V2.Publication.hold base.val (bytes.val.map UScalar.val) (b.notices.val.map view) := by
  have cast : (UScalar.cast .U64 bytes.len).val = bytes.val.length := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · simp
    · simp; scalar_tac
  obtain ⟨last, add, val⟩ := specResult (UScalar.add_spec (x := base)
    (y := UScalar.cast .U64 bytes.len) (by rw [cast]; exact room))
  rw [cast] at val
  have bound : b.notices.val.length ≤ Std.Usize.max := b.notices.slice.property
  let p := fun x : Item => x.1 != last
  have le : (b.notices.val.takeWhile p).length ≤ b.notices.val.length := by
    have h := congrArg List.length (List.takeWhile_append_dropWhile (l := b.notices.val) (p := p))
    simp only [List.length_append] at h; omega
  have mk := checkedMk (ty := .Usize) (n := (b.notices.val.takeWhile p).length) (by scalar_tac)
  have next := drainPrefix b.notices.deref 0 last
  unfold before at next
  simp [hold, lift, core.slice.Slice.last, byteEq, V2.Publication.hold, add, core.slice.Slice.iter,
    Iterator.take_while.trait_default, Iterator.take_while.default, Iterator.count.default, next]
  split
  · have eq : (fun x : Item => x.1.val != last.val) = p := by
      funext x; apply Bool.eq_iff_iff.mpr; simp [p]
    obtain ⟨take, drop⟩ := parts b.notices.val p
    unfold p at mk le eq take drop
    simp [alloc.vec.Vec.deref, mk, alloc.vec.Vec.split_off, le, eq, take, drop, V2.Publication.holdAt,
      List.takeWhile_map, List.dropWhile_map, Function.comp_def, view, ← val]
  · simp [empty]

end Publication.Offsets

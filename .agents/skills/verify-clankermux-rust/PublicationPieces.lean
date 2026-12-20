import PublicationOffsets

open Aeneas Aeneas.Std Result entry entry.journal.publication
open core.iter core.iter.traits.iterator core.iter.adapters core.ops.function

namespace Publication.Offsets

inductive Runs {I : Type} (it : Iterator I Std.Usize) : I → List Nat → Prop
  | stop {s t} (done : it.next s = ok (none, t)) : Runs it s []
  | step {s t n ns} (got : it.next s = ok (some n, t)) (rest : Runs it t ns) :
    Runs it s (n.val :: ns)

def indices := IteratorRange range.StepUsize

theorem rangeRuns (i limit : Std.Usize) :
    Runs indices ⟨i, limit⟩ (List.range' i.val (limit.val - i.val)) := by
  by_cases lt : i.val < limit.val
  · have room : i.val < UScalar.max .Usize := by scalar_tac
    let n := UScalar.ofNatCore (ty := .Usize) (i.val + 1) (by scalar_tac)
    have diff : limit.val - i.val = (limit.val - n.val) + 1 := by simp [n]; omega
    rw [diff, List.range'_succ]
    refine Runs.step (n := i) ?_ (rangeRuns n limit)
    simp [indices, range.IteratorRange.next, range.StepUsize, range.UScalarStep, core.cmp.PartialOrdUsize,
      liftFun2, core.cmp.impls.PartialOrdUsize.lt, lt, range.UScalarStep.forward_checked, room, n]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt lt), List.range'_zero]
    refine Runs.stop (t := ⟨i, limit⟩) ?_
    simp [indices, range.IteratorRange.next, range.StepUsize, range.UScalarStep, core.cmp.PartialOrdUsize,
      liftFun2, core.cmp.impls.PartialOrdUsize.lt, lt]
termination_by limit.val - i.val
decreasing_by simp; omega

variable {I P : Type} {it : Iterator I Std.Usize} {s : I} {xs : List Nat}

private theorem sameNext {t : I} (eq : it.next s = it.next t) (h : Runs it t xs) : Runs it s xs := by
  cases h with
  | stop done => exact .stop (eq.trans done)
  | step got rest => exact .step (eq.trans got) rest

theorem filtered (run : Runs it s xs) (fn : FnMut P Std.Usize Bool) (c : P)
    (keep : Nat → Bool) (good : ∀ i : Std.Usize, i.val ∈ xs → fn.call_mut c i = ok (keep i.val, c)) :
    Runs (filter.Filter.Insts.CoreIterTraitsIteratorIterator it fn) (s, c) (xs.filter keep) := by
  induction run with
  | @stop a b done =>
    simp only [List.filter_nil]
    refine Runs.stop (t := (b,c)) ?_
    change filter.Filter.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    rw [filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
    simp [done]
  | @step a b n ns got _ ih =>
    specialize ih (fun i hi => good i (by simp [hi]))
    have call := good n (by simp)
    have step : filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it fn (a, c) =
        if keep n.val then ok (some n, (b, c)) else
          filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it fn (b, c) := by
      rw [filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
      simp [got, call]
    cases h : keep n.val
    · simp [h] at step ⊢
      exact sameNext step ih
    · simp [h] at step ⊢
      exact Runs.step step ih

theorem mappedRuns (run : Runs it s xs) (fn : FnMut P Std.Usize Std.Usize) (c : P)
    (good : ∀ i : Std.Usize, i.val ∈ xs → ∃ n, fn.call_mut c i = ok (n, c) ∧ n.val = i.val + 1) :
    Runs (map.Map.Insts.CoreIterTraitsIteratorIterator it fn) ⟨s, c⟩ (xs.map (· + 1)) := by
  induction run with
  | @stop a b done =>
    refine Runs.stop (t := ⟨b, c⟩) ?_
    simp [map.Map.Insts.CoreIterTraitsIteratorIterator.next, done]
  | @step a b n ns got _ ih =>
    obtain ⟨y, call, eq⟩ := good n (by simp)
    rw [List.map_cons, ← eq]
    refine Runs.step (n := y) ?_ (ih (fun i hi => good i (by simp [hi])))
    simp [map.Map.Insts.CoreIterTraitsIteratorIterator.next, got, call]

theorem cut (bytes : Slice Std.U8) (i : Std.Usize) (inside : i.val < bytes.val.length) :
    pieces.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool.call_mut bytes i =
      ok (V2.Publication.cut (bytes.val.map UScalar.val) i.val, bytes) := by
  obtain ⟨x, atI, rfl⟩ := specResult (Slice.index_usize_spec bytes i inside)
  simp [pieces.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool.call_mut, atI, V2.Publication.cut,
    List.getElem?_eq_getElem inside]
  by_cases pos : i > 0#usize
  · obtain ⟨j, diff, val⟩ := checkedDiff i 1#usize (by scalar_tac)
    obtain ⟨y, atJ, rfl⟩ := specResult (Slice.index_usize_spec bytes j (by scalar_tac))
    simp [diff, atJ, val, List.getElem?_eq_getElem (show i.val - 1 < bytes.val.length by omega)]
    split_ifs <;> simp_all; try scalar_tac
    apply Bool.eq_iff_iff.mpr; simp; scalar_tac
  · have zero : i.val = 0 := by scalar_tac
    simp [zero]
    split_ifs <;> simp_all


def endings := filter.Filter.Insts.CoreIterTraitsIteratorIterator
  (map.Map.Insts.CoreIterTraitsIteratorIterator
    (filter.Filter.Insts.CoreIterTraitsIteratorIterator indices
      pieces.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool)
    pieces.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize)
  pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool

theorem boundaries (bytes : Slice Std.U8) :
    ∃ chain xs last, pieces bytes = ok chain ∧ Runs endings chain.1 xs ∧
      chain.2 = some last ∧ xs ++ [last.val] = V2.Publication.ends (bytes.val.map UScalar.val) := by
  have range := rangeRuns 0#usize bytes.len
  simp [← List.range_eq_range'] at range
  have cuts := filtered range pieces.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool bytes
    (V2.Publication.cut (bytes.val.map UScalar.val)) (fun i hi => cut bytes i (List.mem_range.mp hi))
  have next := mappedRuns cuts pieces.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize ()
    (by
      intro i hi
      have bound := List.mem_range.mp (List.mem_of_mem_filter hi)
      obtain ⟨j, add, val⟩ := specResult (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      exact ⟨j, by simp [pieces.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut, add],
        by simpa using val⟩)
  have ends := filtered next pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool bytes
    (· < bytes.val.length) (fun i _ => by
      simp [pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool.call_mut])
  simp [pieces, Iterator.filter.default, Iterator.map.default, Iterator.chain.default, sources.once.once,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  exact ⟨_, ends, by simp [V2.Publication.ends]⟩

theorem write (bytes : Slice Std.U8) (base : Std.U64) (start stop : Std.Usize)
    (order : start.val ≤ stop.val) (inside : stop.val ≤ bytes.val.length)
    (room : base.val + stop.val ≤ UScalar.max .U64) :
    ∃ offset part, journal.piece.write bytes base start stop = ok (offset, part) ∧
      offset.val = base.val + stop.val ∧ part.val = (bytes.val.take stop.val).drop start.val := by
  have cast : (UScalar.cast .U64 stop).val = stop.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    simp; scalar_tac
  obtain ⟨offset, add, pos⟩ := specResult (UScalar.add_spec (x := base)
    (y := UScalar.cast .U64 stop) (by rw [cast]; exact room))
  rw [cast] at pos
  simp [journal.piece.write, journal.piece.Terminal.handler_mut, journal.piece.Terminal.vt_write,
    lift, add, pos, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    order, inside]
  simp [List.slice, List.drop_take]

end Publication.Offsets

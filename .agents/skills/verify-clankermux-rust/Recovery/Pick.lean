import Recovery.Listing
open Aeneas Aeneas.Std Result startup V2.Recovery
set_option maxHeartbeats 1200000
namespace Recovery
noncomputable section

abbrev Attempts := alloc.vec.Vec std.path.PathBuf

theorem prune (d : Directory) (n : FileName) (xs : List FileName)
    (it : core.slice.iter.Iter Item) (v : Attempts)
    (pending : it.slice.val.drop it.i = xs.map (entry d))
    (room : v.val.length + xs.length ≤ Std.Usize.max) :
    ∃ w, pick_loop0_loop0 it v (.child d n) = ok w ∧
      w.val = v.val ++ (xs.filter (· != n)).map (.child d ·) := by
  unfold pick_loop0_loop0
  induction xs generalizing it v with
  | nil =>
    rw [loop.eq_def]
    have done : it.slice.val.length ≤ it.i := List.drop_eq_nil_iff.mp pending
    simp [pick_loop0_loop0.body, core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr done]
  | cons x xs ih =>
    have valid : it.i < it.slice.val.length := by
      by_contra! h
      simp [List.drop_eq_nil_of_le h] at pending
    rw [List.drop_eq_getElem_cons valid, List.map_cons, List.cons.injEq] at pending
    rw [loop.eq_def]
    have next : core.slice.iter.IteratorSliceIter.next it =
        ok (some (entry d x), {it with i := it.i + 1}) := by
      simp [core.slice.iter.IteratorSliceIter.next, valid]
      exact (Slice.getElem_Nat_eq it.slice it.i valid).trans pending.1
    dsimp only
    rw [pick_loop0_loop0.body]
    simp [next, entry, core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default, std.path.PathBuf.Insts.CoreCmpPartialEqPathBuf.eq,
      std.path.PathBuf.Insts.CoreCloneClone.clone]
    simp only [List.length_cons] at room
    by_cases h : x = n
    · simpa [h] using ih {it with i := it.i+1} v pending.2 (by omega)
    · obtain ⟨v', hp, hv⟩ := ProgramProof.push v (.child d x) (by omega)
      simpa [h, hp, hv] using ih {it with i := it.i+1} v' pending.2 (by rw [hv]; simp; omega)

abbrev Back := core.iter.adapters.rev.Rev (core.slice.iter.Iter Item)

private theorem reverseStep (d : Directory) (x : FileName) (xs : List FileName)
    (it : Back) (zero : it.iter.i = 0)
    (pending : it.iter.slice.val = (x :: xs).reverse.map (entry d)) :
    ∃ next : Back,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Item) it =
          ok (some (entry d x), next) ∧ next.iter.i = 0 ∧
          next.iter.slice.val = xs.reverse.map (entry d) := by
  simp only [List.reverse_cons, List.map_append, List.map_singleton] at pending
  have valid : it.iter.i < it.iter.slice.val.length := by simp [pending, zero]
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.slice.iter.IteratorSliceIter.next_back, valid]
  simp [pending, zero]

def returned (d : Directory) : Outcome → core.result.Result (Option Loaded) core.io.error.Error
  | .empty => .Ok none
  | .skip => .Err .failed
  | .loaded n h => .Ok (some (loaded d n h))

def path (d : Directory) : Target → std.path.PathBuf
  | .session => .session d
  | .child n => .child d n

def Picked (d : Directory) (ns : List FileName) (o : Outcome)
    (r : Result (core.result.Result (Option Loaded) core.io.error.Error × Attempts)) : Prop :=
  ∃ v, r = ok (returned d o, v) ∧ v.val = match o with
    | .loaded _ _ => (finish ns o).attempts.map (path d)
    | _ => []

def fresh : Attempts := alloc.vec.Vec.new std.path.PathBuf

private theorem selectLoop (d : Directory) (valid : Valid d) (ns : List FileName)
    (entries : Entries) (allNames : entries.val = ns.map (entry d))
    (xs : List FileName) (it : Back) (zero : it.iter.i = 0)
    (pending : it.iter.slice.val = xs.reverse.map (entry d)) :
    Picked d ns (validate engine d.session d.files (choose d.files xs))
      (pick_loop0 it (.session d) entries fresh) := by
  unfold pick_loop0
  induction xs generalizing it with
  | nil =>
    rw [loop.eq_def]
    simp [Picked, pick_loop0.body, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back, pending, zero, choose, validate, returned, fresh]
  | cons x xs ih =>
    obtain ⟨next, step, hz, rest⟩ := reverseStep d x xs it zero pending
    specialize ih next hz rest
    rw [loop.eq_def, pick_loop0.body]
    simp only [step, bind_ok, choose, inspect, entry, core.option.Option.is_none]
    cases h : generation x with
    | none => simpa using ih
    | some k =>
      simp [std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref, completeness, core.result.Result.Insts.CoreOpsTry.branch]
      cases hc : V2.Recovery.complete (d.files x) with
      | none =>
        simp [Picked, checked, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          returned, validate, fresh]
      | some b =>
        cases b
        · simpa [checked] using ih
        · have dv : alloc.vec.Vec.deref entries = entries.slice := by
            apply Slice.ext
            simp [alloc.vec.Vec.deref]
            rfl
          simp [checked, metadata d x valid, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, dv]
          have hp := prune d x ns ⟨entries.slice, 0⟩ fresh
            (by simpa [alloc.vec.Vec.val] using allNames)
            (by have bound := entries.property; rw [allNames] at bound; simpa [fresh] using bound)
          obtain ⟨w, hw, targets⟩ := hp
          cases hh : (d.files x).header with
          | none =>
            simp [Picked, hh, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              returned, validate, fresh]
          | some hdr =>
            cases hgood : accepts engine d.session hdr <;>
              simp [Picked, hh, Option.filter, hgood, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                returned, validate, show fresh.val = [] from rfl, hw, targets, finish, Function.comp_def, path]

theorem selection (d : Directory) (valid : Valid d) (ns : List FileName)
    (entries : Entries) (allNames : entries.val = ns.map (entry d)) :
    Picked d ns (validate engine d.session d.files (choose d.files ns.reverse))
      (pick (.session d) entries fresh) := by
  simp [pick, alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
  apply selectLoop d valid ns entries allNames ns.reverse
  · rfl
  · simpa [alloc.vec.Vec.val] using allNames

end
end Recovery

import Model.Funs
open Aeneas Aeneas.Std Result entry entry.size
namespace Viewport

abbrev Pair := Std.U16 × Std.U16

def Minimum (xs : List proto.message.Cells) (size : Option Pair) :=
  match size with
  | none => xs = []
  | some (cols, rows) =>
    (∀ v ∈ xs, cols.val ≤ v.cols.val ∧ rows.val ≤ v.rows.val) ∧
    (∃ v ∈ xs, cols = v.cols) ∧ (∃ v ∈ xs, rows = v.rows)

private theorem minU16 (x y : U16) : core.cmp.impls.OrdU16.min x y = min x y := by
  simp only [core.cmp.impls.OrdU16.min, min_def, ← not_lt, ite_not]

private theorem includeReport {xs : List proto.message.Cells} {cols rows : U16}
    (h : Minimum xs (some (cols, rows))) (v : proto.message.Cells) :
    Minimum (xs ++ [v]) (some (min cols v.cols, min rows v.rows)) := by
  obtain ⟨bounds, ⟨c, hc, ec⟩, ⟨r, hr, er⟩⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨Nat.le_trans (min_le_left cols v.cols) (bounds w hw).1,
             Nat.le_trans (min_le_left rows v.rows) (bounds w hw).2⟩
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨min_le_right cols w.cols, min_le_right rows w.rows⟩
  · rcases min_choice cols v.cols with e | e
    · exact ⟨c, List.mem_append_left _ hc, e.trans ec⟩
    · exact ⟨v, by simp, e⟩
  · rcases min_choice rows v.rows with e | e
    · exact ⟨r, List.mem_append_left _ hr, e.trans er⟩
    · exact ⟨v, by simp, e⟩

open Session.smallest.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentOptionCells
  renaming call_mut → fetch

private theorem firstReport (xs : List Attachment) (n : Nat) :
    ∃ o k, seekSlice fetch xs n () = ok (o, n + k, ()) ∧
      xs.filterMap Attachment.viewport =
        match o with
        | none => []
        | some v => v :: (xs.drop k).filterMap Attachment.viewport := by
  induction xs generalizing n with
  | nil => exact ⟨none, 0, rfl, rfl⟩
  | cons a xs ih =>
    cases h : a.viewport with
    | none =>
      obtain ⟨o, k, step, rest⟩ := ih (n + 1)
      refine ⟨o, k + 1, ?_, ?_⟩
      · rw [show n + (k + 1) = n + 1 + k by omega, ← step, seekSlice]
        simp [fetch, h]
      · rw [List.filterMap_cons_none h, List.drop_succ_cons]
        exact rest
    | some v =>
      refine ⟨some v, 1, ?_, List.filterMap_cons_some h⟩
      rw [seekSlice]
      simp [fetch, h]

theorem smallest (s : Session) :
    ∃ size, s.smallest = ok size ∧
      Minimum (s.attached.val.filterMap (fun a => a.viewport)) size := by
  obtain ⟨o, k, step, reports⟩ := firstReport s.attached.val 0
  rw [Nat.zero_add] at step
  simp [Session.smallest, alloc.vec.Vec.deref, core.slice.Slice.iter,
    entry.core.iter.traits.iterator.Iterator.filter_map.default,
    entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next,
    entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold]
  rw [step, reports]
  cases o with
  | none =>
    refine ⟨none, ?_, rfl⟩
    simp [entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some v =>
    have seed : Minimum [v] (some (v.cols, v.rows)) := by simp [Minimum]
    simp [entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, fetch,
      Session.smallest.closure_1.Insts.CoreOpsFunctionFnMutPairPairU16U16CellsPairU16U16.call_mut,
      lift, minU16]
    generalize s.attached.val.drop k = xs
    change ∃ size, _ ∧ Minimum ([v] ++ xs.filterMap Attachment.viewport) size
    generalize [v] = seen, v.cols = cols, v.rows = rows at seed ⊢
    induction xs generalizing seen cols rows with
    | nil => exact ⟨some (cols, rows), by simp [pure], by simpa using seed⟩
    | cons a xs ih =>
      rw [List.foldlM_cons]
      cases e : a.viewport with
      | none => simpa [List.filterMap_cons, e] using ih seen cols rows seed
      | some v => simpa [List.filterMap_cons, e] using ih _ _ _ (includeReport seed v)

private theorem seekOwner (xs : List Attachment) (id : Std.U64) (start : Nat) :
    ∃ n, seekSlice (fun c a => ok (if a.id = c then some () else none, c))
        xs start id = ok ((if id ∈ xs.map Attachment.id then some () else none), n, id) := by
  induction xs generalizing start with
  | nil => exact ⟨start, rfl⟩
  | cons a xs ih =>
    by_cases h : a.id = id
    · exact ⟨start + 1, by simp [seekSlice, h]⟩
    · simpa [seekSlice, h, Ne.symm h] using ih (start + 1)

theorem chooseSize (s : Session) (current : proto.message.Size)
    (cols rows : Std.U16) (source : Source) :
    ∃ chosen owner, s.decide current cols rows source =
        ok (chosen, {s with size_owner := owner}) ∧
      match source, s.size_policy with
      | .Resize, _ => chosen = (cols, rows) ∧ owner = none
      | .Attachment id, .Latest => chosen = (cols, rows) ∧
          owner = if id ∈ s.attached.val.map Attachment.id then some id else none
      | .Attachment _, .Smallest => owner = s.size_owner ∧
          ∃ size, Minimum (s.attached.val.filterMap (fun a => a.viewport)) size ∧
            chosen = size.getD (current.cols, current.rows)
      | .Attachment _, .Fixed => chosen = (current.cols, current.rows) ∧ owner = s.size_owner := by
  cases source with
  | Resize => exact ⟨_, _, rfl, rfl, rfl⟩
  | Attachment id =>
    obtain ⟨trace, exited, body, attached, policy, owner⟩ := s
    cases policy with
    | Fixed => exact ⟨_, _, rfl, rfl, rfl⟩
    | Smallest =>
      obtain ⟨size, hs, hmin⟩ := smallest ⟨trace, exited, body, attached, .Smallest, owner⟩
      refine ⟨_, _, ?_, rfl, size, hmin, rfl⟩
      cases size <;> simp [Session.decide, hs, core.option.Option.unwrap_or]
    | Latest =>
      obtain ⟨n, hs⟩ := seekOwner attached.val id 0
      simp [Session.decide, core.slice.Slice.iter,
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
        Session.decide.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut,
        alloc.vec.Vec.deref, hs, core.bool.Bool.then_some]
      split <;> simp

namespace Example

private def current : proto.message.Size := ⟨100#u16, 30#u16, none, none⟩

private def viewers (policy : proto.message.SizePolicy) : Session :=
  ⟨⟨current, none, none, false, false⟩, none, .Live ⟨none, false⟩,
    .from [⟨1#u64, none, false⟩, ⟨2#u64, some ⟨100#u16, 30#u16⟩, false⟩, ⟨3#u64, none, false⟩,
    ⟨4#u64, some ⟨80#u16, 40#u16⟩, false⟩] (by scalar_tac), policy, match policy with | .Latest => some 4#u64 | _ => none⟩

private def absent : Session :=
  ⟨⟨current, none, none, false, false⟩, none, .Live ⟨none, false⟩,
    .from [⟨4#u64, none, false⟩] (by scalar_tac), .Smallest, none⟩

theorem reports :
    (viewers .Smallest).decide current 80#u16 40#u16 (.Attachment 4#u64) =
      ok ((80#u16, 30#u16), viewers .Smallest) ∧
    absent.decide current 80#u16 40#u16 (.Attachment 5#u64) = ok ((100#u16, 30#u16), absent) ∧
    (viewers .Latest).decide ⟨80#u16, 40#u16, none, none⟩ 81#u16 40#u16 (.Attachment 5#u64) =
      ok ((81#u16, 40#u16), {viewers .Latest with size_owner := none}) := by
  simp [absent, current, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    lift, core.cmp.impls.OrdU16.min, viewers, Session.decide, Session.smallest,
    alloc.vec.Vec.deref, core.slice.Slice.iter,
    entry.core.iter.traits.iterator.Iterator.filter_map.default,
    entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next,
    entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.fold,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, seekSlice,
    Session.smallest.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentOptionCells.call_mut,
    Session.decide.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, List.foldlM, List.drop,
    entry.core.bool.Bool.then_some, core.option.Option.unwrap_or,
    Session.smallest.closure_1.Insts.CoreOpsFunctionFnMutPairPairU16U16CellsPairU16U16.call_mut]
end Example

end Viewport

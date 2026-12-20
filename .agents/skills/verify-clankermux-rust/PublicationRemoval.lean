import PublicationRetirement

open Aeneas Aeneas.Std Result

namespace Publication

theorem removeNow (live : lifecycle.State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max)
    (out : lifecycle.Trace lifecycle.Removal) :
    ∃ next, lifecycle.remove_now live id out = ok (next,
      match terminal (slots live id) with
      | some handle => out ++ [.Mark handle true, .Close handle .Removed,
          .Wake handle, .Erase id, .SessionRemoved id]
      | none => out) ∧
      visible (slots next) id = false := by
  obtain ⟨next, retired, hidden⟩ := retirement live id fits
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  refine ⟨next, ?_, hidden⟩
  cases found : terminal (slots live id) <;>
    simp [lifecycle.remove_now, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      alloc.string.String.as_str, room, retired, found, lifecycle.Trace.emit,
      alloc.string.String.Insts.CoreCloneClone.clone, List.append_assoc]

end Publication

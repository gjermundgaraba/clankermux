import Frames
import PagesView

open Aeneas Aeneas.Std Result entry proto.message

namespace Pages

theorem optionCopy {T : Type} (c : core.clone.Clone T) (x : Option T)
    (same : ∀ y, c.clone y = ok y) :
    core.option.Option.Insts.CoreCloneClone.clone c x = ok x := by
  cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, same]

theorem vectorCopy {T : Type} (c : core.clone.Clone T) (x : alloc.vec.Vec T)
    (same : ∀ y, c.clone y = ok y) : alloc.vec.CloneVec.clone c x = ok x := by
  have h := Slice.clone_spec (s := x.slice) (clone := c.clone) (fun y _ => same y)
  obtain ⟨y, hy, heq⟩ := specResult h
  subst y
  simp [alloc.vec.CloneVec.clone, hy]

theorem stringCopy (x : Option String) :
    core.option.Option.Insts.CoreCloneClone.clone alloc.string.String.Insts.CoreCloneClone x = ok x :=
  optionCopy _ _ (fun _ => rfl)

theorem recordCopy (r : StatusRecord) : StatusRecord.Insts.CoreCloneClone.clone r = ok r := by
  simp [StatusRecord.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone,
    ProgramState.Insts.CoreCloneClone.clone, stringCopy,
    optionCopy core.clone.CloneU8 _ (fun _ => rfl), optionCopy core.clone.CloneBool _ (fun _ => rfl)]

theorem attentionCopy (a : Attention) : Attention.Insts.CoreCloneClone.clone a = ok a := by
  simp [Attention.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone,
    ProgramState.Insts.CoreCloneClone.clone, stringCopy]

theorem peerCopy (p : Peer) : Peer.Insts.CoreCloneClone.clone p = ok p := by
  simp [Peer.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]

theorem attachmentCopy (a : AttachmentInfo) : AttachmentInfo.Insts.CoreCloneClone.clone a = ok a := by
  simp [AttachmentInfo.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone,
    stringCopy, peerCopy, optionCopy Cells.Insts.CoreCloneClone _ (fun _ => rfl)]

theorem recordsCopy (xs : alloc.vec.Vec StatusRecord) :
    alloc.vec.CloneVec.clone StatusRecord.Insts.CoreCloneClone xs = ok xs :=
  vectorCopy _ _ recordCopy

theorem sessionCopy (s : Session) : Session.Insts.CoreCloneClone.clone s = ok s := by
  simp [Session.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone,
    stringCopy, Status.Insts.CoreCloneClone.clone, OnExit.Insts.CoreCloneClone.clone,
    vectorCopy alloc.string.String.Insts.CoreCloneClone _ (fun _ => rfl),
    optionCopy core.clone.CloneU32 _ (fun _ => rfl),
    optionCopy Exit.Insts.CoreCloneClone _ exitCopies,
    vectorCopy AttachmentInfo.Insts.CoreCloneClone _ attachmentCopy,
    optionCopy Command.Insts.CoreCloneClone _ (fun _ => rfl),
    optionCopy (core.clone.CloneallocvecVec StatusRecord.Insts.CoreCloneClone) _ recordsCopy,
    optionCopy Attention.Insts.CoreCloneClone _ attentionCopy,
    SizeInfo.Insts.CoreCloneClone.clone, SizePolicy.Insts.CoreCloneClone.clone,
    optionCopy core.clone.CloneU64 _ (fun _ => rfl)]

theorem deref (text : String) (fits : text.utf8ByteSize ≤ Std.U32.max) :
    ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok s ∧ decodeStr s = text := by
  have size : text.toByteArray.size ≤ Std.U32.max := by simpa using fits
  rw [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, dite_eq_left size]
  refine ⟨_, rfl, ?_⟩
  simp only [decodeStr, toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def]
  change String.fromUTF8Lossy ⟨(text.toByteArray.data.toList.map (fun b : UInt8 => UInt8.ofNat b.toNat)).toArray⟩ = text
  simp
  exact String.fromUTF8Lossy_eq_of_isValidUTF8 text.isValidUTF8

theorem cutoff (s : String) (n : Nat) :
    let k := (V2.truncate s n).utf8ByteSize
    V2.truncate s k = V2.truncate s n ∧ k ≤ s.utf8ByteSize := by
  have max := V2.maximal s.toList n
  have le := V2.truncate_le s n
  let t := V2.truncate s n
  have lhs := V2.maximal s.toList t.utf8ByteSize
  have h1 := lhs.2 _ max.1 (Nat.le_refl _)
  have h2 := max.2 _ lhs.1 ((V2.fitting_le ..).trans le)
  refine ⟨congrArg String.ofList (h2.eq_of_length_le h1.length_le), ?_⟩
  obtain ⟨ys, hy⟩ := max.1
  have hs := congrArg String.ofList hy
  rw [String.ofList_append, String.ofList_toList] at hs
  have h := congrArg String.utf8ByteSize hs
  rw [String.utf8ByteSize_append] at h
  unfold V2.truncate
  omega

theorem truncate (text : String) (max : Std.Usize) (fits : text.utf8ByteSize ≤ Std.U32.max) :
    entry.pages.truncate text max = ok (V2.truncate text max.val) := by
  obtain ⟨s, call, eq⟩ := deref text fits
  have ⟨same, le⟩ := cutoff text max.val
  simp [pages.truncate, call, core.str.Str.floor_char_boundary, eq]
  rw [checkedMk (by scalar_tac)]
  simp [alloc.string.String.truncate, same, Nat.min_eq_right le]

end Pages

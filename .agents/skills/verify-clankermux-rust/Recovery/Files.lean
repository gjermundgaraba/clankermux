import Recovery.Funs
open Aeneas Aeneas.Std Result startup V2.Recovery
set_option maxHeartbeats 1200000
namespace Recovery
noncomputable section

def Fits (s : String) := s.toByteArray.data.toList.length ≤ Std.Usize.max

structure Valid (d : Directory) : Prop where
  session : ∀ s, d.session = some s → Fits s
  headers : ∀ n h, (d.files n).header = some h → h.version < 2^32 ∧ Fits h.session

def engine := "ghostty-vt@1.1.0"

theorem borrowBytes (n : FileName) (h : n.length ≤ Std.Usize.max) :
    ∃ s, borrow n = ok s ∧ raw s = n := by
  unfold borrow
  rw [dite_eq_left h]
  refine ⟨_, rfl, ?_⟩
  simp [raw, Function.comp_def]

private theorem textEq (a b : String) :
    a.toByteArray.data = b.toByteArray.data ↔ a = b := by
  constructor
  · exact fun h => String.toByteArray_inj.mp (ByteArray.ext h)
  · exact fun h => congrArg (fun s : String => s.toByteArray.data) h

def checked {α : Type} : Option α → core.result.Result α core.io.error.Error
  | some a => .Ok a
  | none => .Err .failed

theorem absence (k : core.io.error.ErrorKind) :
    absent k = ok (match k with
      | .NotFound | .NotADirectory => true
      | _ => false) := by
  cases k <;> rfl

theorem directoryName (n : Option std.ffi.os_str.OsStr) :
    utf8 n = match n with
      | none => ok none
      | some s => startup.string s := by
  cases n <;> rfl

private theorem query (d : Directory) (n : FileName) (s : Str) (v : Stat) (xs : List Str)
    (obs : std.fs.metadata std.path.PathBuf.Insts.CoreConvertAsRefPath (.leaf d n s) =
      ok (statResult v)) :
    complete_files_loop (s :: xs) (.child d n) =
      match regular v with
      | some true => complete_files_loop xs (.child d n)
      | r => ok (checked r) := by
  rw [complete_files_loop, loop.eq_def, complete_files_loop.body]
  simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    std.path.Path.join, Shared0T.Insts.CoreConvertAsRef.as_ref,
    Str.Insts.CoreConvertAsRefPath.as_ref, obs]
  cases v <;> simp [regular, statResult, checked, absence, core.io.error.Error.kind, std.fs.Metadata.is_file,
    complete_files_loop]

private theorem jsonName : SESSION_JSON = toStr V2.Persist.metadataName := by
  unfold SESSION_JSON
  rfl

private theorem snapshotName : SNAPSHOT = toStr V2.Persist.snapshotName := by
  unfold SNAPSHOT
  rfl

theorem completeness (d : Directory) (n : FileName) :
    startup.complete (.child d n) = ok (checked (V2.Recovery.complete (d.files n))) := by
  have json := query d n SESSION_JSON (d.files n).metadata [SNAPSHOT] (by
    simp [std.fs.metadata, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref, jsonName])
  have snap := query d n SNAPSHOT (d.files n).snapshot [] (by
    have ne : toStr V2.Persist.snapshotName ≠ toStr V2.Persist.metadataName := by decide +kernel
    simp [std.fs.metadata, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref, snapshotName, ne])
  have last : complete_files_loop [] (.child d n) = ok (.Ok true) := by
    rw [complete_files_loop, loop.eq_def, complete_files_loop.body]
    simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
  simp [startup.complete, complete_files, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Aeneas.Std.Array.make]
  rw [json, snap, last]
  cases ha : regular (d.files n).metadata with
  | none => simp [V2.Recovery.complete, ha]
  | some a =>
    cases a <;> cases hb : regular (d.files n).snapshot <;>
      simp [V2.Recovery.complete, ha, hb, checked]
    split <;> simp_all

def loaded (d : Directory) (n : FileName) (h : Header) : Loaded :=
  ⟨parkFile h, .leaf d n (toStr V2.Persist.snapshotName)⟩

theorem metadata (d : Directory) (n : FileName) (valid : Valid d) :
    read_generation (.session d) (.child d n) =
      ok (checked (((d.files n).header.filter (accepts engine d.session)).map (loaded d n))) := by
  have e : raw ghostty_vt.ENGINE = engine.toByteArray.data.toList := by unfold ghostty_vt.ENGINE; decide +kernel
  simp [read_generation, std.path.Path.join, Shared0T.Insts.CoreConvertAsRef.as_ref, Str.Insts.CoreConvertAsRefPath.as_ref, std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
    jsonName, snapshotName, read_session_json]
  cases hf : (d.files n).header with
  | none =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some h =>
    obtain ⟨hv, hs⟩ := valid.headers n h hf
    obtain ⟨x, hx, rx⟩ := borrowBytes _ hs
    have test : (⟨BitVec.ofNat 32 h.version⟩ : Std.U32).val = h.version := by
      simpa [UScalar.val] using hv
    have ver : VERSION.val = version := by unfold VERSION; rfl
    simp [core.result.Result.Insts.CoreOpsTry.branch, test, ver, invalid, Option.filter, accepts,
      startup.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne, e, textEq, std.path.Path.file_name,
      startup.alloc.string.String.as_str, parkFile, hx, utf8, std.ffi.os_str.OsStr.to_str]
    cases hd : d.session with
    | none =>
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        checked]
    | some id =>
      obtain ⟨y, hy, ry⟩ := borrowBytes _ (valid.session id hd)
      simp [hy, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq, startup.Str.Insts.CoreCmpPartialEqStr.eq, rx, ry, textEq, checked]
      split_ifs <;> simp_all [loaded, parkFile]

end
end Recovery

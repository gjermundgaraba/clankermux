import Recovery.Files
import ProgramProof
open Aeneas Aeneas.Std Result startup V2.Recovery
set_option maxHeartbeats 1200000
namespace Recovery
noncomputable section

abbrev Item := Option Std.U64 × std.path.PathBuf
abbrev Entries := alloc.vec.Vec Item

def entry (d : Directory) (n : FileName) : Item :=
  ((generation n).map (fun k => ⟨BitVec.ofNat 64 k⟩), .child d n)

def sortOrder : core.cmp.Ord Item :=
  Pair.Insts.CoreCmpOrd (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdU64)
    std.path.PathBuf.Insts.CoreCmpOrd

theorem comparison (d : Directory) (a b : FileName) :
    sortOrder.cmp (entry d a) (entry d b) =
      ok (if rank a < rank b then .lt else if rank a = rank b then compare a b else .gt) := by
  cases ha : generation a <;> cases hb : generation b <;>
    simp [entry, sortOrder, rank, ha, hb, Pair.Insts.CoreCmpOrd.cmp,
      core.option.Option.Insts.CoreCmpOrd.cmp, std.path.PathBuf.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU64.cmp, liftFun2]
  rename_i x y
  have ax : (⟨BitVec.ofNat 64 x⟩ : Std.U64).val = x := by
    simpa [UScalar.val] using generationBound a x ha
  have by' : (⟨BitVec.ofNat 64 y⟩ : Std.U64).val = y := by
    simpa [UScalar.val] using generationBound b y hb
  rw [ax, by']
  rcases Nat.lt_trichotomy x y with h|h|h
  · simp [Std.compare_eq_lt.mpr h, h]
  · simp [h]
  · simp [Std.compare_eq_gt.mpr h, Nat.not_lt.mpr h.le, Nat.ne_of_gt h]

theorem sortEntries (d : Directory) (ns : List FileName) :
    (ns.map (entry d)).mergeSort (lessOrEqual sortOrder) =
      (ns.mergeSort earlier).map (entry d) := by
  symm
  apply List.map_mergeSort
  intro a _ b _
  simp only [lessOrEqual, comparison, Result.ok.injEq, earlier]
  rcases Nat.lt_trichotomy (rank a) (rank b) with h|h|h
  · simp [h]
  · have le : compare a b = .lt ∨ compare a b = .eq ↔ a ≤ b := by
      rw [← Std.isLE_compare]
      cases compare a b <;> decide
    simp only [h, lt_self_iff_false, ite_false, ite_true, true_and, false_or, le]
  · simp [Nat.not_lt.mpr h.le, Nat.ne_of_gt h]

def Enumeration (d : Directory) (xs : Option (List FileName))
    (r : Result (core.result.Result Entries core.io.error.Error)) : Prop :=
  match xs with
  | none => r = ok (.Err .failed)
  | some ns => ∃ v, r = ok (.Ok v) ∧ v.val = (ns.mergeSort earlier).map (entry d)

def NamesFit (xs : List (Option FileName)) :=
  ∀ n, some n ∈ xs → n.length ≤ Std.Usize.max

def children (d : Directory) (xs : List (Option FileName)) :=
  xs.map (Option.map (std.path.Path.child d))

private theorem gather (d : Directory) (xs : List (Option FileName)) (before : List FileName)
    (v : Entries) (current : v.val = before.map (entry d))
    (room : v.val.length + xs.length ≤ Std.Usize.max) (lengths : NamesFit xs) :
    Enumeration d ((xs.mapM id).map (before ++ ·)) (collect_loop (children d xs) v) := by
  rw [collect_loop, loop.eq_def]
  cases xs with
  | nil =>
    simp [Enumeration, children, collect_loop.body, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
      lift, alloc.vec.Vec.deref_mut, core.slice.Slice.sort_unstable]
    simp [alloc.vec.Vec.val]
    change (v.val.mergeSort (lessOrEqual sortOrder)) = _
    rw [current, sortEntries]
  | cons x xs =>
    cases x with
    | none =>
      simp [Enumeration, children, collect_loop.body, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some n =>
      obtain ⟨s, hs, rs⟩ := borrowBytes n (lengths n (.head _))
      obtain ⟨w, push, added⟩ := ProgramProof.push v (entry d n) (by simp at room; omega)
      have step := gather d xs (before ++ [n]) w (by simp [added, current])
        (by simp at room; simp [added]; omega) (fun m h => lengths m (.tail _ h))
      have iter : collect_loop.body (children d (some n :: xs)) v = ok (.cont (children d xs,w)) := by
        simp [children, collect_loop.body, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
          core.result.Result.Insts.CoreOpsTry.branch, std.fs.DirEntry.file_name, std.fs.DirEntry.path,
          std.ffi.os_str.OsString.Insts.CoreOpsDerefDerefOsStr.deref, std.ffi.os_str.OsStr.to_string_lossy,
          alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref, hs, core.str.Str.parse]
        unfold U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
        unfold entry at push
        split <;> rename_i e <;> rw [rs] at e <;> simp [core.result.Result.ok, e] at push ⊢
        · rename_i k hk
          have hnum : UScalar.ofNatCore k (ty := .U64) (generationBound _ _ hk) =
              (⟨BitVec.ofNat 64 k⟩ : Std.U64) := by
            apply UScalar.eq_of_val_eq
            rw [UScalar.ofNatCore_val_eq]
            symm
            simpa [UScalar.val] using generationBound _ _ hk
          rw [hnum, push]; simp
        · rw [push]; simp
      simp only [iter, bind_ok]
      cases hx : xs.mapM id <;> simpa [hx, collect_loop, Function.comp_def] using step


theorem enumeration (d : Directory) (bounds : ∀ xs, d.listing = some xs →
    xs.length ≤ Std.Usize.max ∧ NamesFit xs) :
    Enumeration d (d.listing.bind (List.mapM id)) (collect (.session d)) := by
  simp [collect, std.fs.read_dir, Shared0T.Insts.CoreConvertAsRef.as_ref,
    std.path.Path.Insts.CoreConvertAsRefPath.as_ref]
  cases hl : d.listing with
  | none =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Enumeration]
  | some xs =>
    obtain ⟨room, names⟩ := bounds xs hl
    simpa [children, core.result.Result.Insts.CoreOpsTry.branch] using
      gather d xs [] (alloc.vec.Vec.new Item) (by simp) (by simpa) names

end
end Recovery

import V2.SaveFile
import V2.Restore

namespace V2.Restart
open Recovery

def header (f : SaveCut.File) : Recovery.Header :=
  ⟨f.version, f.engine, f.session.id⟩

def loaded (f : SaveCut.File) (n : FileName) : Restore.Saved :=
  ⟨f.session, f.commands, n⟩

structure Retained (d : Directory) (n : FileName) (g : Nat) (f : SaveCut.File) : Prop where
  location : d.session = some f.session.id
  names : ∃ ns, d.listing.bind (List.mapM id) = some ns ∧ n ∈ ns ∧
    ∀ m ∈ ns, m ≠ n → rank m < rank n
  canonical : n = (toString g).toUTF8.data.toList
  pair : (d.files n).metadata = .regular ∧ (d.files n).snapshot = .regular
  decoded : (d.files n).header = some (header f)

open Persist in
def Replaced (w : World) (root : Path) (id : String) (first : Bool) (image : Image) (dst : Path) :=
  let dir := root ++ [id]
  let temp := dir ++ ["." ++ toString image.generation]
  let created := w.issue (.mkdir dir true dirMode)
  let cleared := created.issue (.removeTree temp)
  let ready := cleared.issue (.mkdir temp false dirMode)
  let commit := Persist.generation root dir temp first image
  w.answer = true ∧ cleared.answer = true ∧
    (Persist.run ready commit.replace).world.trace = ready.trace ++ commit.stage.map (·, true) ++
      [(.publish temp dst, true)]

open Persist in
theorem renamed (w : World) (root : Path) (id : String) (first : Bool) (image : Image)
    (published : (save w root id first image).outcome.published = true) :
    Replaced w root id first image (root ++ [id, toString image.generation]) := by
  simp only [save] at published
  split at published
  · rename_i created
    split at published
    · rename_i cleared
      rw [cleanupPreservesPublication] at published
      refine ⟨created, cleared, ?_⟩
      simpa only [Persist.generation, List.append_assoc, List.cons_append, List.nil_append]
        using beforeRename _ _ published
    · contradiction
  · contradiction

theorem recoverRetained (d : Directory) (n : FileName) (g : Nat) (f : SaveCut.File)
    (h : Retained d n g f) (bound : g < 2^64) (format : f.version = Recovery.version) :
    (recover f.engine d.session d.files d.listing).outcome = .loaded n (header f) := by
  have number : generation n = some g := h.canonical ▸ Recovery.canonical g bound
  obtain ⟨ns, listed, found, lt⟩ := h.names
  have sorted := ordered ns
  have perm := (List.reverse_perm (ns.mergeSort earlier)).trans (List.mergeSort_perm ns earlier)
  have first : choose d.files (ns.mergeSort earlier).reverse = .selected n := by
    rw [← perm.mem_iff] at found
    generalize (ns.mergeSort earlier).reverse = xs at *
    cases xs with
    | nil => contradiction
    | cons m rest =>
      have eq : m = n := by
        apply Decidable.byContradiction
        intro diff
        have smaller := lt m (perm.mem_iff.mp (.head _)) diff
        have inside : n ∈ rest := (List.mem_cons.mp found).resolve_left (Ne.symm diff)
        have le := (List.pairwise_cons.mp sorted).1 n inside
        simp only [earlier, decide_eq_true_eq] at le
        omega
      subst m
      simp [choose, inspect, number, (completePair _).mpr h.pair]
  simp [recover, listed, first, validate, h.decoded, accepts, header, format, h.location, finish]

theorem restartArchive (engine stamp : String) (page : Session)
    (rows : Program.Table) (commands : List Command) (n : FileName)
    (l : Restore.Limits) (inspect : Bool) :
    let file := SaveCut.archive engine stamp page rows commands
    let view := Restore.visible (loaded file n) l inspect
    view.label = page.label ∧ view.id = page.id ∧ view.argv = page.argv ∧
    view.cwd = page.cwd ∧ view.cursor = page.cursor ∧ view.size = ⟨page.size.policy, none⟩ ∧
    view.command = Command.current commands ∧ view.pid = none ∧
    view.programStatus = (if inspect then some (Program.resolved
      (Program.restored (Program.all rows.rows)).rows) else none) ∧
    view.status = (if page.exitedAt.isSome then .exited else .restored) := by
  simp [SaveCut.archive, loaded, Restore.visible, Restore.load, Restore.retained]
  rfl

end V2.Restart

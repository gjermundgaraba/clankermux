import Recovery.Pick
import ReadDispatch
open Aeneas Aeneas.Std Result startup V2.Recovery
set_option maxHeartbeats 1200000
namespace Recovery
noncomputable section

def Bounds (d : Directory) := ∀ xs, d.listing = some xs →
  xs.length ≤ Std.Usize.max ∧ NamesFit xs

def observe (d : Directory) := recover engine d.session d.files d.listing

theorem perSession (d : Directory) (valid : Valid d) (bounds : Bounds d) :
    ∃ ns o, observe d = finish ns o ∧ Picked d ns o (load_session (.session d) fresh) := by
  have enum := enumeration d bounds
  unfold Enumeration at enum
  unfold observe recover
  cases hx : d.listing.bind (List.mapM id) with
  | none =>
    rw [hx] at enum
    refine ⟨[], .skip, rfl, ?_⟩
    simp [load_session, enum, Picked, returned, fresh, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some ns =>
    rw [hx] at enum
    obtain ⟨entries, call, exactNames⟩ := enum
    refine ⟨ns.mergeSort earlier, _, rfl, ?_⟩
    simpa [load_session, call, core.result.Result.Insts.CoreOpsTry.branch] using
      selection d valid _ entries exactNames

def restored (d : Directory) : Outcome → List Loaded
  | .loaded n h => [loaded d n h]
  | _ => []

theorem startupResult (d : Directory) (valid : Valid d) (bounds : Bounds d)
    (out : alloc.vec.Vec Loaded) (room : out.val.length < Std.Usize.max) :
    ∃ after attempts,
      startup.one (.session d) out fresh false = ok (after, attempts, (observe d).warn) ∧
      after.val = out.val ++ restored d (observe d).outcome ∧
      attempts.val = (observe d).attempts.map (path d) := by
  obtain ⟨ns, o, ho, v, call, actions⟩ := perSession d valid bounds
  rw [ho]
  simp only [startup.one, std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref, bind_ok, call]
  cases o with
  | skip => simp [finish, returned, restored, actions]
  | empty =>
    have empty : v.val = [] := actions
    obtain ⟨w, push, more⟩ := ProgramProof.push v (.session d) (by rw [empty]; simp; scalar_tac)
    simp [finish, returned, restored, path, std.path.PathBuf.Insts.CoreCloneClone.clone, push, more, empty]
  | loaded n h =>
    obtain ⟨w, push, more⟩ := ProgramProof.push out (loaded d n h) room
    simp [finish, returned, restored, push, more, actions]

open ReadDispatch in
theorem decode (calls : Calls) (f : inspect.std.fs.File) (rows : inspect.Rows)
    (reg : inspect.Registry) (s : inspect.Session) (key : inspect.ReadKey)
    (budget : Std.Usize) (reason : String)
    (miss : inspect.Recent.get ReadIndex.keyEq reg.reads key s.revision = ok none)
    (failed : (if V2.Read.screenOnly (ReadIndex.region rows) then f.screen else f.full) = .Err reason) :
    serve calls reg s key (frozen calls f rows key.format budget) = ok (.Err (.Internal, "")) := by
  simp [serve, ReadDispatch.finish, miss, frozen, failed]

open ReadDispatch in
theorem demandResult (d : Directory) (valid : Valid d) (bounds : Bounds d)
    (n : FileName) (h : Header) (success : (observe d).outcome = .loaded n h)
    (files : std.path.PathBuf → inspect.std.fs.File)
    (calls : Calls) (reg : inspect.Registry) (p : inspect.proto.message.ReadParams)
    (s : inspect.Session) (b : inspect.Parked) (parked : s.body = .Parked b)
    (short : p.session.utf8ByteSize ≤ Std.U32.max) (id : reg.id = p.session)
    (same : p.session = h.session) (found : reg.observed = some s)
    (frame scroll : Std.Usize) (limit : inspect.proto.limits.cap reg.config.limits.max_frame = ok frame)
    (lines : inspect.proto.limits.cap reg.config.limits.scrollback = ok scroll)
    (rows : inspect.Rows) (args : inspect.Rows.of p = ok (.Ok rows)) (read : rows ≠ .LastCommand)
    (opened : b.snapshot_path = .Ok (files (loaded d n h).snapshot_path))
    (stat : inspect.std.fs.Metadata) (metadata : (files (loaded d n h).snapshot_path).stat = .Ok stat) :
    ∃ after attempts,
      startup.one (.session d) (alloc.vec.Vec.new Loaded) fresh false = ok (after, attempts, false) ∧
      after.val = [loaded d n h] ∧
      ∀ x ∈ after.val, p.session = x.file.session.id ∧
        let key := start p rows
        let stamp : inspect.FileStamp := ⟨stat.dev, stat.ino, (stat.seconds,stat.nanos), stat.length⟩
        call calls reg p = serve calls reg s {key with file := some stamp}
          (frozen calls (files x.snapshot_path) rows key.format
            (core.num.Usize.saturating_sub frame inspect.REPLY_MARGIN)) := by
  obtain ⟨a, b, run, result, _⟩ := startupResult d valid bounds (alloc.vec.Vec.new Loaded)
    (by simp; scalar_tac)
  have unwarned : (observe d).warn = false := by
    obtain ⟨xs, o, ho, _⟩ := perSession d valid bounds
    rw [ho] at success ⊢
    cases o <;> simp [V2.Recovery.finish] at *
  have unique : a.val = [loaded d n h] := by simp [result, success, restored]
  refine ⟨a, b, unwarned ▸ run, unique, ?_⟩
  rw [unique]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  refine ⟨same, ?_⟩
  rw [dispatch calls reg p s short id found frame scroll limit lines rows args]
  simp [ReadDispatch.path, start, read, parked, opened, metadata]

abbrev Reports := alloc.vec.Vec (Attempts × Bool)
abbrev Flattened := startup.core.iter.adapters.flatten.Flatten std.fs.ReadDir
  (core.result.Result std.fs.DirEntry core.io.error.Error) std.fs.DirEntry (startup.core.result.IntoIter std.fs.DirEntry)

def dirs (ds : List (Option Directory)) : Flattened :=
  ⟨ds.map (Option.map std.path.Path.session)⟩

def next := startup.core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
  std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError
  (core.result.Result.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter std.fs.DirEntry core.io.error.Error)
  (startup.core.result.IntoIter.Insts.CoreIterTraitsIteratorIterator std.fs.DirEntry)

private theorem ignoreEntryError (ds : List (Option Directory)) :
    next (dirs (none :: ds)) = next (dirs ds) := by
  unfold next startup.core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
  rw [loop.eq_def]
  simp [dirs, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
    core.result.Result.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.result.Result.ok, startup.core.result.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

private theorem mapped (ds : List (Option Directory)) (reports : Reports)
    (out : alloc.vec.Vec Loaded) :
    load_loop.body ⟨dirs ds, ()⟩ reports out = (do
      let (item, iter) ← next (dirs ds)
      match item with
      | none => ok (.done (out, reports))
      | some dir =>
        let (out', attempts, warning) ← startup.one dir out fresh false
        let more ← reports.push (attempts, warning)
        ok (.cont (⟨iter, ()⟩, more, out'))) := by
  unfold load_loop.body core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  simp [next, load.closure.Insts.CoreOpsFunctionFnMutTupleDirEntryPathBuf.call_mut,
    std.fs.DirEntry.path, fresh]
  congr 1
  funext ⟨item, iter⟩
  cases item <;> simp

def fromDir (d : Directory) := restored d (observe d).outcome
def report (d : Directory) := ((observe d).attempts.map (path d), (observe d).warn)
def effects (rs : Reports) := rs.val.map (fun r => (r.1.val, r.2))

private theorem visits (xs : List (Option Directory)) (reports : Reports)
    (out : alloc.vec.Vec Loaded)
    (ready : ∀ d, some d ∈ xs → Valid d ∧ Bounds d)
    (fits : out.val.length + xs.length ≤ Std.Usize.max)
    (room : reports.val.length + xs.length ≤ Std.Usize.max) :
    ∃ loaded rs, load_loop ⟨dirs xs, ()⟩ reports out = ok (loaded, rs) ∧
      loaded.val = out.val ++ (listed (some xs)).flatMap fromDir ∧
      effects rs = effects reports ++ (listed (some xs)).map report := by
  induction xs generalizing out reports with
  | nil =>
    have done : next (dirs []) = ok (none, dirs []) := by
      unfold next startup.core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
      rw [loop.eq_def]
      simp [dirs, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next]
    rw [load_loop, loop.eq_def]
    simp [mapped, done, listed]
  | cons x xs ih =>
    simp only [List.length_cons] at fits room
    have tail := fun d h => ready d (List.mem_cons_of_mem x (a := some d) (l := xs) h)
    cases x with
    | none =>
      have skipped : load_loop ⟨dirs (none :: xs), ()⟩ reports out =
          load_loop ⟨dirs xs, ()⟩ reports out := by
        unfold load_loop
        rw [loop.eq_def]
        conv => rhs; rw [loop.eq_def]
        dsimp only
        rw [mapped, mapped, ignoreEntryError]
      rw [skipped]
      simpa [listed] using ih reports out tail (by omega) (by omega)
    | some d =>
      have step : next (dirs (some d :: xs)) = ok (some (.session d), dirs xs) := by
        unfold next startup.core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
        rw [loop.eq_def]
        simp [dirs, std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
          core.result.Result.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
          core.result.Result.ok, startup.core.result.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
      obtain ⟨valid, bounds⟩ := ready d (.head _)
      obtain ⟨a, b, call, changes, pruned⟩ := startupResult d valid bounds out (by omega)
      obtain ⟨rs, added, updated⟩ := ProgramProof.push reports (b, (observe d).warn) (by omega)
      have limit : a.val.length + xs.length ≤ Std.Usize.max := by
        rw [changes, List.length_append]
        cases (observe d).outcome <;> simp [restored] <;> omega
      specialize ih rs a tail limit (by rw [updated]; simp; omega)
      rw [load_loop, loop.eq_def]
      dsimp only
      rw [mapped, step]
      simpa [call, added, changes, effects, updated, pruned, report, fromDir, listed,
        load_loop, Function.comp_def] using ih

theorem loadAll (root : Option (List (Option Directory)))
    (ready : ∀ xs, root = some xs →
      xs.length ≤ Std.Usize.max ∧ ∀ d, some d ∈ xs → Valid d ∧ Bounds d) :
    ∃ loaded rs, startup.load (.root root) (alloc.vec.Vec.new (Attempts × Bool)) = ok (loaded, rs) ∧
      loaded.val = (listed root).flatMap fromDir ∧ effects rs = (listed root).map report := by
  cases root with
  | none =>
    simp [startup.load, std.fs.read_dir, Shared0T.Insts.CoreConvertAsRef.as_ref,
      std.path.Path.Insts.CoreConvertAsRefPath.as_ref, listed, effects]
  | some xs =>
    obtain ⟨bound, ok⟩ := ready xs rfl
    have visits' := visits xs (alloc.vec.Vec.new (Attempts × Bool)) (alloc.vec.Vec.new Loaded)
      ok (by simpa) (by simpa)
    simpa [startup.load, std.fs.read_dir, Shared0T.Insts.CoreConvertAsRef.as_ref,
      std.path.Path.Insts.CoreConvertAsRefPath.as_ref, startup.core.iter.traits.iterator.Iterator.flatten.default,
      core.iter.traits.iterator.Iterator.map.default, effects, dirs] using visits'

namespace Example

def file : Header := ⟨3, engine, "s"⟩
def dir (status : Stat) (header : Option Header) : Directory :=
  ⟨some "s", some [some [49], some [50]],
    fun n => if n = [50] then ⟨.regular, status, header⟩ else ⟨.regular, .regular, some file⟩⟩

theorem run (status : Stat) (header : Option Header) (given : header = none ∨ header = some file) :
    ∃ a b,
      startup.one (.session (dir status header)) (alloc.vec.Vec.new Loaded) fresh false =
        ok (a, b, (observe (dir status header)).warn) ∧
      a.val = restored (dir status header) (observe (dir status header)).outcome ∧
      b.val = (observe (dir status header)).attempts.map (path (dir status header)) := by
  have fit : Fits "s" := by unfold Fits; change 1 ≤ Std.Usize.max; scalar_tac
  have valid : Valid (dir status header) := by
    constructor
    · simpa [dir] using fit
    · intro n h eq
      have hf : h = file := by
        rcases given with rfl|rfl <;> simp [dir] at eq <;> split at eq <;> simp_all
      subst h
      exact ⟨by decide, fit⟩
  have bounds : Bounds (dir status header) := by
    simp [Bounds, dir, NamesFit]
    scalar_tac
  simpa using startupResult _ valid bounds (alloc.vec.Vec.new Loaded) (by simp; scalar_tac)

theorem discardOlder :
    observe (dir .regular (some file)) = ⟨.loaded [50] file, [.child [49]], false⟩ ∧
    observe (dir .missing (some file)) = ⟨.loaded [49] file, [.child [50]], false⟩ ∧
    observe (dir .failed (some file)) = ⟨.skip, [], true⟩ ∧
    observe (dir .regular none) = ⟨.skip, [], true⟩ := by
  simp only [observe, dir, recover, List.mapM_cons, List.mapM_nil, id_eq, Option.bind_some,
    Option.pure_def, Option.bind_eq_bind, List.mergeSort_pair]
  decide

end Example
end
end Recovery

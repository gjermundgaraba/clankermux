import Persist.Funs
open Aeneas Aeneas.Std Result V2.Persist

namespace Persist

theorem state (env : os.Env) :
    persist.state_dir env = ok (stateDir (env "XDG_STATE_HOME") (env "HOME")) := by
  have xdg : os.text (toStr "XDG_STATE_HOME") = "XDG_STATE_HOME" := by decide +kernel
  have home : os.text (toStr "HOME") = "HOME" := by decide +kernel
  cases hx : env "XDG_STATE_HOME" <;> cases hh : env "HOME"
  all_goals
    simp [persist.state_dir, os.Env.var_os, persist.core.option.Option.filter,
      core.option.Option.map, core.option.Option.or_else, core.option.Option.unwrap_or_else,
      persist.state_dir.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionPath.call_once,
      persist.state_dir.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleOsStringPath.call_once,
      persist.state_dir.closure_2.Insts.CoreOpsFunctionFnOnceTuplePath.call_once,
      persist.state_dir.closure.Insts.CoreOpsFunctionFnOnceTupleShared0OsStringBool.call_once,
      P.Insts.CoreOpsFunctionFnOnceTupleOsStringPath.call_once, os.OsString.is_empty,
      os.Path.from, os.Path.join, os.Path.literal, stateDir, *]
    first | decide +kernel | (split_ifs <;> simp_all <;> decide +kernel)

theorem sessions (c : persist.Registry) :
    persist.Registry.sessions_dir c = ok (c.config.state_dir ++ ["sessions"]) := by
  simp [persist.Registry.sessions_dir, os.Path.join]; decide +kernel

def result (a : Attempt) (sys : os.Sys) :
    Result (core.result.Result Unit persist.Error × os.Sys) :=
  ok (if a.ok then .Ok () else .Err .Other, {sys with world := a.world})

local macro "steps" : tactic => `(tactic|
  repeat' first | rfl | contradiction | (
    split_ifs with h
    all_goals simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

theorem sync (s : os.Sys) (p : Path) :
    persist.sync_dir s p = result (run s.world (barrier p)) s := by
  simp [persist.sync_dir, os.File.open, os.File.sync_all, os.call, os.answer, os.advance,
    run, barrier, result]
  steps

theorem fresh (s : os.Sys) (p : Path) (b : Slice Std.U8) :
    persist.write_file s p b = result (run s.world (file p (os.bytes b))) s := by
  simp [persist.write_file, os.OpenOptions.new, os.OpenOptions.write, os.OpenOptions.create_new,
    os.OpenOptions.mode, os.OpenOptions.open, os.File.write_all, os.File.sync_all, os.call,
    os.answer, os.advance, run, file, fileMode, result]
  steps

theorem remove (s : os.Sys) (root : Path) (id : Str) :
    persist.remove s root id =
      ok {s with world := s.world.issue (.removeTree (root ++ [os.text id]))} := by
  simp [persist.remove, os.Path.join, os.remove_dir_all, os.call, os.advance]

def observed (e : os.Entry) : Entry := ⟨e.entryPath, e.number.map (·.val)⟩

theorem prunes (s : os.Sys) (generation : Std.U64) (entry : os.Entry) (es : List os.Entry) :
    persist.write_loop.body generation (entry :: es) s =
      ok (.cont (es, {s with world := prune s.world generation.val entry.entryPath (entry.number.map (·.val))})) := by
  rcases entry with ⟨p, _ | n⟩ <;>
    simp [persist.write_loop.body, core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next,
      os.Entry.parsed, core.result.Result.is_ok_and,
      persist.write.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once, prune]
  split <;> simp [os.Entry.path, os.remove_dir_all, os.call, os.advance]

theorem eachEntry (n : Std.U64) (s : os.Sys) (entries : List os.Entry) :
    persist.write_loop entries s n =
      ok {s with world := scan n.val s.world (entries.map observed)} := by
  unfold persist.write_loop
  induction entries generalizing s with
  | nil =>
    rw [loop.eq_1]
    simp [persist.write_loop.body, scan, core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next]
  | cons e es ih =>
    rw [loop.eq_1]
    simp [prunes, scan, observed]
    exact ih _

theorem release (s : os.Sys) (r : persist.Registry) :
    persist.Registry.release r s = ok {s with world := s.world.issue (.unlock r.lock)} := by
  simp [persist.Registry.release, os.flock, os.advance]

def admission (s : os.Sys) (c : persist.Config) : core.result.Result persist.Registry persist.Error :=
  if (run s.world (lockPlan c.state_dir)).ok then .Ok ⟨c, c.state_dir ++ ["lock"]⟩
  else if s.world.answer && (s.world.replies[1]?).getD true && s.busy then .Err .Busy
  else .Err .Other

theorem acquire (s : os.Sys) (c : persist.Config) :
    persist.acquire s c =
      ok (admission s c, {s with world := (run s.world (lockPlan c.state_dir)).world}) := by
  have lock : os.text (toStr "lock") = "lock" := by decide +kernel
  have second (w : World) (op : Operation) : (w.issue op).answer = (w.replies[1]?).getD true := by
    rcases w with ⟨_ | ⟨_, _ | _⟩, _⟩ <;> rfl
  simp [persist.acquire, os.DirBuilder.new, os.DirBuilder.recursive, os.DirBuilder.mode,
    os.DirBuilder.create, os.Path.join, lock, os.OpenOptions.new, os.OpenOptions.write,
    os.OpenOptions.create, os.OpenOptions.truncate, os.OpenOptions.mode, os.OpenOptions.open,
    os.flock, os.call, os.answer, os.advance, admission, run, lockPlan, dirMode, fileMode, second]
  split_ifs <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err,
    persist.acquire.closure.Insts.CoreOpsFunctionFnOnceTupleErrnoError.call_once,
    os.from_errno, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem chain (w : World) (a b : List Operation) :
    run w (a ++ b) = if (run w a).ok then run (run w a).world b else run w a := by
  induction a generalizing w with
  | nil => rfl
  | cons op rest ih =>
    cases h : w.answer <;> simp [h, run, ih]

private theorem asRun (w : World) (c : Commit) :
    (c.perform w).attempt = run w (c.replace ++ c.barriers) := by
  rw [chain]
  simp only [Commit.perform, Report.attempt]
  cases (run w c.replace) with
  | mk ok w =>
    cases ok
    · rfl
    · cases (run w c.barriers) with
      | mk b _ => cases b <;> rfl

def image (s : os.Sys) (f : persist.ParkFile) (n : Std.U64) (b : Slice Std.U8) : Image :=
  ⟨n.val, os.bytes (alloc.vec.Vec.deref (s.encoded f)), os.bytes b⟩

private theorem json : os.text persist.SESSION_JSON = metadataName := by
  unfold persist.SESSION_JSON
  decide +kernel

private theorem snapshot : os.text persist.SNAPSHOT = snapshotName := by
  unfold persist.SNAPSHOT
  decide +kernel

theorem publish (s : os.Sys) (root : Path) (f : persist.ParkFile) (n : Std.U64)
    (b : Slice Std.U8) (dir temp : Path) (first : Bool) :
    persist.write.closure.Insts.CoreOpsFunctionFnMutTupleResultTupleError.call_mut
      (s, f, temp, b, dir, n, first, root) () =
      (do
        let (r, after) ← result ((generation root dir temp first (image s f n b)).perform s.world).attempt s
        ok (r, (after, f, temp, b, dir, n, first, root),
          fun c : persist.write.closure => (c.1, f, temp, b, dir, n, first, root))) := by
  rw [asRun]
  simp [persist.write.closure.Insts.CoreOpsFunctionFnMutTupleResultTupleError.call_mut,
    fresh, sync, os.encode, os.Path.join, os.Path.join_string, os.decimal,
    os.rename, os.call, os.answer, os.advance, json, snapshot, result, Commit.replace,
    generation, image, List.append_assoc, chain, run]
  steps

def swept (s : os.Sys) (n : Std.U64) (r : Report) :=
  r.sweep n.val ((s.entries.filterMap id).map observed)

def saved (s : os.Sys) (root : Path) (f : persist.ParkFile) (n : Std.U64) (b : Slice Std.U8) :=
  save s.world root f.session.id (!s.existsDir (root ++ [f.session.id])) (image s f n b)

theorem write (s : os.Sys) (root : Path) (f : persist.ParkFile) (n : Std.U64)
    (b : Slice Std.U8) :
    persist.write s root f n b = result (swept s n (saved s root f n b)).attempt s := by
  simp [persist.write, os.Path.join_id, os.Path.is_dir, os.DirBuilder.new, os.DirBuilder.recursive,
    os.DirBuilder.mode, os.DirBuilder.create, os.Path.join_string, os.dot_number, os.remove_dir_all,
    os.call, os.answer, os.advance, saved, save, dirMode, publish, image, result, Report.attempt, finish,
    persist.write.closure, os.read_dir, core.result.Result.is_err, swept, Report.sweep, eachEntry,
    core.iter.traits.iterator.Iterator.flatten.default]
  steps

abbrev Records := alloc.vec.Vec persist.proto.message.StatusRecord

def changed (f : persist.ParkFile) (label : String) (records : Records) :=
  {f with session := {f.session with label, program_status := some records}}

def storedFile (s : os.Sys) (p : Path) := s.read (p.dropLast ++ [metadataName])

def encoded (s : os.Sys) (p : Path) (label : String) (records : Records) :=
  os.bytes (s.encoded (changed (storedFile s p) label records)).deref

theorem rewrite (s : os.Sys) (p : Path) (label : String) (records : Records) :
    persist.rewrite s p label records =
      result (V2.Persist.rewrite s.world (if p.isEmpty then none else some p.dropLast)
        (encoded s p label records)).attempt s := by
  cases hp : p.isEmpty
  · simp [persist.rewrite, encoded, changed, storedFile, os.Path.parent, hp, core.option.Option.ok_or_else,
      os.read_session_json, os.Path.join, os.Path.join_string, os.dot, json, os.call, os.answer,
      os.advance, os.remove_file, os.encode, fresh, sync, os.rename, V2.Persist.rewrite, metadata,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases hw : s.world.answer
    · simp [result, Report.attempt, Outcome.ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [asRun, result, Commit.replace, List.append_assoc, chain, run]
      steps
  · simp [persist.rewrite, os.Path.parent, hp, core.option.Option.ok_or_else,
      persist.rewrite.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
      V2.Persist.rewrite, result, Report.attempt, Outcome.ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem conflict (s : os.Sys) (c : persist.Config)
    (busy : s.busy = true) (w : s.world.replies = [true,true,false]) :
    persist.acquire s c =
      ok (.Err .Busy, {s with world := (run s.world (lockPlan c.state_dir)).world}) := by
  rw [acquire]
  have h : ¬ (run s.world (lockPlan c.state_dir)).ok = true := by simp [admitted, w]
  simp [admission, h, World.answer, w, busy]

theorem start (env : os.Env) (s : os.Sys) (allowed : s.world.replies = []) :
    let root := stateDir (env "XDG_STATE_HOME") (env "HOME")
    (do
      let dir ← persist.state_dir env
      let (r, after) ← persist.acquire s ⟨dir⟩
      match r with
      | .Ok registry =>
        let sessions ← persist.Registry.sessions_dir registry
        let unlocked ← persist.Registry.release registry after
        ok (some sessions, unlocked)
      | .Err _ => ok (none, after)) =
      ok (some (root ++ ["sessions"]),
          {s with world := (run s.world (lockPlan root)).world.issue (.unlock (root ++ ["lock"]))}) := by
  simp [state, acquire, admission, admitted, allowed, World.answer, sessions, release]

namespace Example

def demo (f : persist.ParkFile) (replies : List Bool) : os.Sys :=
  ⟨{replies}, fun _ => false, false, fun _ => f, fun _ => .from [123#u8,125#u8] (by scalar_tac), []⟩

def payload : Slice Std.U8 := .from [0#u8, 255#u8] (by scalar_tac)

theorem commit (f : persist.ParkFile) :
    let s := demo f []
    let r := saved s ["sessions"] f 4#u64 payload
    r.outcome = .saved ∧
    persist.write s ["sessions"] f 4#u64 payload = ok (.Ok (), {s with world := r.world}) := by
  dsimp only
  rw [write]
  exact ⟨rfl, rfl⟩

theorem postRename (f : persist.ParkFile) :
    let s := demo f (List.replicate 8 true ++ [false])
    let p := ["4","snapshot.ghostsnp"]
    let r := V2.Persist.rewrite s.world (some ["4"]) (os.bytes (s.encoded f).deref)
    r.outcome = .publishedError ∧
    persist.rewrite s p "demo" (.new _) = ok (.Err .Other, {s with world := r.world}) := by
  dsimp only
  rw [rewrite]
  exact ⟨rfl, rfl⟩

end Example
end Persist

import Marker.Funs
import Record
import Life
import V2.MarkerFile

open Aeneas Aeneas.Std Result marker
namespace MarkerFile

def stored (v : env.Fields) : V2.MarkerFile.Stored :=
  ⟨Follow.status v.exit, v.offset.val, v.incomplete⟩

def fields (c : logcheck.Completion) : env.Fields := ⟨c.exit, c.offset, c.incomplete⟩

theorem create (dir : env.Path) (id : Str) :
    marker.create dir id =
      if dir.create id (toStr ".log") 0#usize then ok (.Ok ⟨dir.write, none⟩)
      else ok (.Err .prepare) := by
  simp [marker.create, env.tempfile.Builder.new, env.tempfile.Builder.prefix,
    env.tempfile.Builder.suffix, env.tempfile.Builder.rand_bytes, env.tempfile.Builder.tempfile_in]

def Published (id : Str) (r : env.Outcome env.Receipt) : V2.MarkerFile.Publication → Prop
  | .noTemp => r = ok (.Err .prepare)
  | .writeFailed expected => ∃ v, r = ok (.Err (.write v)) ∧ stored v = expected
  | .refused expected => ∃ v, r = ok (.Err (.persist ⟨id, v⟩)) ∧ stored v = expected
  | .published expected => ∃ v, r = ok (.Ok ⟨id, v⟩) ∧ stored v = expected

theorem publish (dir : env.Path) (id : Str) (c : logcheck.Completion) :
    Published id (marker.publish dir id c)
      (V2.MarkerFile.publish (Follow.completion c) dir.prepared
        (dir.write (fields c)) (dir.link id (fields c))) := by
  simp [V2.MarkerFile.publish, marker.publish, env.tempfile.NamedTempFile.new_in,
    env.tempfile.NamedTempFile.persist_noclobber, env.serde_json.to_writer,
    env.Path.join, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, fields,
    bind_ok, bind_tc_eq]
  split_ifs <;> simp_all [Published, stored, V2.MarkerFile.store, Follow.completion]

def fault : env.Fault → V2.MarkerFile.Fault
  | .notFound => .notFound
  | .other => .other

def input (r : env.Reader) : V2.MarkerFile.Input := ⟨r.bytes, r.failed⟩

def observed : Except env.Fault env.File → Except V2.MarkerFile.Fault V2.MarkerFile.Handle
  | .error e => .error (fault e)
  | .ok f => .ok ⟨match f.stat with
      | .error e => .error (fault e)
      | .ok b => .ok b, input f.input⟩

def Opened (observation : Except env.Fault env.File) (r : env.Outcome env.File) : Prop :=
  match V2.MarkerFile.checked (observed observation) with
  | .error e => ∃ reason, r = ok (.Err (.file reason)) ∧ fault reason = e
  | .ok expected =>
    ∃ f, observation = .ok f ∧ input f.input = expected ∧ r = ok (.Ok f)

local macro "openSimp" : tactic => `(tactic|
  simp [Opened, fault, V2.MarkerFile.checked, observed, marker.open, global_simps, env.File.options,
    env.Options.read, env.Options.custom_flags, env.Options.open, env.File.metadata,
    env.Metadata.is_file, env.io.Error.other, env.result,
    core.result.Result.Insts.CoreOpsTry.branch, lift,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    Except.bind, Bind.bind, Except.pure, Pure.pure, throw, throwThe, MonadExceptOf.throw,
    bind_tc_eq, bind_ok, *])

theorem opening (dir : env.Path) (id : Str) :
    Opened (dir.openFile id true 133120#i32) (marker.open { dir with target := some id }) := by
  have flags : ((131072#i32 : Std.I32) ||| 2048#i32) = 133120#i32 := by rfl
  match obs : dir.openFile id true 133120#i32 with
  | .error _ | .ok ⟨.error _, _⟩ | .ok ⟨.ok false, _⟩ | .ok ⟨.ok true, _⟩ => openSimp

def parsed (opened : Except env.Fault env.File) (bytes : List UInt8) : Option V2.MarkerFile.Stored :=
  match opened with
  | .error _ => none
  | .ok f => (f.input.parse bytes).map stored

def result :
    core.result.Result logcheck.Completion (proto.message.ErrorCode × String) →
    Option logcheck.log.Marker
  | .Ok c => some (.Found c)
  | .Err (.NoSuchSession, _) => some .Missing
  | .Err (.Internal, _) => some .Invalid
  | _ => none

def expected (dir : env.Path) (id : Str) :=
  let opened := dir.openFile id true 133120#i32
  V2.MarkerFile.lookup 1024 (Slice.val id).length (dir.uuid id) (observed opened) (parsed opened)

theorem notFound (k : marker.core.io.error.ErrorKind) :
    marker.core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq k .NotFound =
      ok (match k with | .NotFound => true | _ => false) := by
  cases k <;> simp [marker.core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
    marker.core.io.error.ErrorKind.read_discriminant]

local macro "readSimp" : tactic => `(tactic|
  simp [result, fault, notFound, Follow.marker, marker.completion, env.uuid.Uuid.try_parse,
    core.result.Result.is_err, marker.core.str.Str.len, env.Path.join,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    completion.closure.Insts.CoreOpsFunctionFnTuplePairErrorCodeString.call,
    completion.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once,
    marker.P.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once,
    marker.internal, env.io.Error.kind, env.io.Error.to_string,
    core.convert.IntoFrom.into, marker.alloc.string.String.Insts.CoreConvertFromShared0Str.from, logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    env.File.take, env.io.BufReader.new, env.serde_json.from_reader, bind_tc_eq, bind_ok, *])

theorem completion (dir : env.Path) (id : Str) :
    ∃ r m, marker.completion dir id = ok r ∧ result r = some m ∧
      Follow.marker (some m) = expected dir id := by
  simp only [expected, V2.MarkerFile.lookup, Bool.and_eq_true, beq_iff_eq]
  by_cases admitted : dir.uuid id = true ∧ (Slice.val id).length = 36
  · rw [ite_eq_left admitted]
    obtain ⟨uuid, size⟩ := admitted
    have opened := opening dir id
    unfold Opened at opened
    split at opened
    · obtain ⟨reason, rejected, rfl⟩ := opened
      rename_i h
      rw [h]
      cases reason <;> readSimp
    · obtain ⟨f, obs, rfl, ready⟩ := opened
      rename_i h
      rw [h]
      readSimp
      simp [V2.MarkerFile.decode, parsed, input, and_comm, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Except.bind, Bind.bind]
      by_cases short : f.input.bytes.length < 1024 <;> cases f.input.failed <;>
        cases f.input.parse (f.input.bytes.take 1024) <;>
        simp [short, stored, Follow.completion, V2.MarkerFile.restore]
  · rw [ite_eq_right admitted]
    by_cases uuid : dir.uuid id = true
    · have size : (Slice.val id).length ≠ 36 := fun eq => admitted ⟨uuid, eq⟩
      readSimp
    · readSimp

theorem diskResponses (dir : env.Path) (path : logcheck.std.path.Path)
    (p : logcheck.proto.message.RecordParams) (fits : p.session.toByteArray.size ≤ Std.U32.max)
    (frame : Std.U64) (timeout : Option Std.U64) (ran : logcheck.read.Ran) :
    let id := toStr p.session fits
    let request : logcheck.proto.message.FollowParams := ⟨p.session, p.after, timeout, p.max_bytes⟩
    ∃ r m, marker.completion dir id = ok r ∧ result r = some m ∧
      Record.Conforms frame
        (logcheck.read.record (Follow.registry p.session (some m) path frame) p ran)
        (V2.Log.finishRecord
          (V2.Log.record (expected dir id) (Follow.file path) p.after.val (p.max_bytes.map UScalar.val))
          ran.consumed.val) ∧
      Follow.agrees
        (logcheck.follow.Registry.follow (Follow.registry p.session (some m) path frame) request none)
        (V2.Log.follow (some (expected dir id)) none (Follow.file path) p.after.val
          (p.max_bytes.map UScalar.val) (timeout.map UScalar.val)) := by
  intro id request
  obtain ⟨r, m, call, projected, read⟩ := completion dir id
  refine ⟨r, m, call, projected, ?_⟩
  rw [← read]
  exact ⟨Record.selection _ _ _ _ fits ran, Follow.checked request (some m) none path frame fits⟩

open V2.Lifecycle

def received (c : logcheck.Completion) : lifecycle.Completion :=
  let exit : lifecycle.proto.message.Exit := match c.exit with
    | .Code n => .Code n
    | .Signal sig => .Signal sig
  ⟨exit, c.offset, c.incomplete, c.unsaved⟩

theorem afterRemoval (s : lifecycle.State) (p : lifecycle.proto.message.FollowParams)
    (fits : p.session.toByteArray.size ≤ Std.U32.max)
    (job : Job) (c : logcheck.Completion)
    (managed : (Life.slot (s.sessions (toStr p.session fits))).managed = some job)
    (done : job.result = some (Follow.completion c))
    (dir : marker.env.Path) (path : logcheck.std.path.Path) (frame : Std.U64) :
    let id := toStr p.session fits
    let reader : Option V2.Log.Watch := if c.unsaved then some ⟨true, some (Follow.completion c)⟩ else none
    ∃ next effects r m request,
      lifecycle.remove_now s p.session [] = ok (next, effects) ∧
      Life.lookup next id (.error .noSuchSession) ∧
      lifecycle.observe next p (some (received c)) = ok request ∧
      request.map Life.poll =
        (if c.unsaved then observe ⟨none, some job⟩ (p.timeout_ms.map UScalar.val)
           (some (Follow.completion c)) else none) ∧
      marker.completion dir id = ok r ∧ result r = some m ∧
      Follow.agrees
        (logcheck.follow.Registry.follow (Follow.registry p.session (some m) path frame)
          (Life.params p) (request.map fun _ => ⟨.Err (), some c⟩))
        (V2.Log.follow (some (expected dir id)) reader
          (Follow.file path) p.after.val (p.max_bytes.map UScalar.val) (p.timeout_ms.map UScalar.val)) := by
  intro id reader
  have translated : Life.completion (received c) = Follow.completion c := by
    obtain ⟨exit, _, _, _⟩ := c
    cases exit <;> rfl
  obtain ⟨r, m, disk, projected, observation⟩ := completion dir id
  obtain ⟨next, effects, request, removed, gone, read, projection, actual⟩ :=
    Life.afterRemoval s p fits (some m) (some (received c)) (fun _ => ⟨.Err (), some c⟩) path frame
  refine ⟨next, effects, r, m, request, removed, gone, read, ?_, disk, projected, ?_⟩
  · cases failed : c.unsaved <;>
      simpa [id, removePlan, retire, Option.filter, managed, done, translated,
        observe, channel, Follow.completion, failed] using projection
  · rw [← observation]
    cases failed : c.unsaved <;>
      simpa [id, removePlan, retire, Option.filter, managed, done, query, observe, channel, reader,
        Follow.completion, Follow.watch, failed, Function.comp_def] using actual

namespace Example

def id := toStr "00000000-0000-4000-8000-000000000001"

def saved : env.Fields := ⟨.Code 7#i32, 4#u64, false⟩

def json := "{\"code\":7,\"offset\":4}".toByteArray.toList

def data := List.replicate 1003 32 ++ json

def directory (bytes : List UInt8) (failed : Bool) : env.Path where
  uuid := fun key => decide (key = id)
  openFile := fun key _ _ =>
    if key = id then .ok ⟨.ok true, ⟨bytes, failed, fun b => if b = data ∨ b = json then some saved else none⟩⟩
    else .error .notFound
  create := fun _ _ _ => true
  prepared := true
  write := fun _ => true
  link := fun _ _ => true
  target := none

private theorem width : (Slice.val id).length = 36 := by
  simp [id, toStr, Aeneas.Std.ByteArray.length_toList]
  decide

private theorem jsonSize : json.length = 21 := by
  simp [json, Aeneas.Std.ByteArray.length_toList]
  decide

private theorem size : data.length = 1024 := by
  simp only [data, List.length_append, List.length_replicate, jsonSize]

theorem found :
    let dir := directory (data ++ [88]) false
    ∃ r m, marker.completion dir id = ok r ∧ result r = some m ∧
      Follow.marker (some m) = .ok ⟨.code 7, 4, false, false⟩ := by
  intro dir
  have cap : (data ++ [88]).take 1024 = data := by rw [← size, List.take_left]
  obtain ⟨r, m, call, projection, h⟩ := completion dir id
  refine ⟨r, m, call, projection, ?_⟩
  simp [expected, dir, directory, V2.MarkerFile.lookup, width, V2.MarkerFile.checked,
    observed, input, V2.MarkerFile.decode, parsed, cap, Pure.pure, Except.pure,
    Except.bind, Bind.bind] at h
  exact h

theorem interrupted :
    let dir := directory json true
    ∃ r m, marker.completion dir id = ok r ∧ result r = some m ∧
      Follow.marker (some m) = .error .internal := by
  intro dir
  obtain ⟨r, m, call, projection, h⟩ := completion dir id
  refine ⟨r, m, call, projection, ?_⟩
  simp [expected, dir, directory, V2.MarkerFile.lookup, width, V2.MarkerFile.checked,
    observed, input, V2.MarkerFile.decode, jsonSize, Pure.pure, Except.pure,
    Except.bind, Bind.bind, throw, throwThe, MonadExceptOf.throw] at h
  exact h

theorem writeRefused :
    let dir := { directory data false with link := fun _ _ => false }
    Published id (marker.publish dir id ⟨.Code 7#i32, 4#u64, false, true⟩)
      (.refused ⟨.code 7, 4, false⟩) := by
  intro dir
  exact publish dir id ⟨.Code 7#i32, 4#u64, false, true⟩

end Example
end MarkerFile

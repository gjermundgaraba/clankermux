import ReadIndex
open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex
namespace ReadDispatch
noncomputable section

abbrev Answer (T : Type) := core.result.Result T (ErrorCode × String)
abbrev Reply := Answer Raw
abbrev Commands := alloc.vec.Vec Std.U8 × Bool
abbrev Source := Term × Rows × ReadFormat × Std.Usize
abbrev Replay := Slice Std.U8 × Size × ReadFormat × Std.Usize × Std.Usize

structure Calls where
  last : Session → Answer Commands
  render : Source → Answer Text
  replay : Replay → Answer Text
  encode : Read → core.result.Result Raw String

def invoke {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B :=
  ⟨⟨⟨fun _ x => ok (f x)⟩, fun _ x => ok (f x,())⟩,fun _ x => ok (f x)⟩

def call (d : Calls) (r : Registry) (p : ReadParams) :=
  inspect.read (invoke d.last) (invoke d.render) (invoke d.replay) (invoke d.encode) r p () () () ()

theorem format (p : ReadParams) :
    inspect.core.option.Option.unwrap_or_default ReadFormat.Insts.CoreDefaultDefault p.format =
      ok (p.format.getD .Text) := by
  cases p.format <;> rfl

def scope : ReadScope → V2.Read.Scope
  | .Screen => .screen
  | .History => .history
  | .Alternate => .alternate
  | .LastCommand => .lastCommand

theorem selected (p : ReadParams) :
    (Rows.of p = ok (.Err (.InvalidRequest,"")) ∧
      V2.Read.select (p.scope.map scope) (p.scrollback.map UScalar.val) = .error .invalidRequest) ∨
    ∃ rows, Rows.of p = ok (.Ok rows) ∧
      V2.Read.select (p.scope.map scope) (p.scrollback.map UScalar.val) = .ok (region rows) := by
  rcases p with ⟨s, sb, f, _ | (_ | _ | _ | _)⟩ <;> cases sb <;>
    simp [V2.Read.select, scope, Rows.of, lift, inspect.core.option.Option.unwrap_or_default,
      ReadScope.Insts.CoreDefaultDefault.default, region,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into]

theorem invalid (d : Calls) (r : Registry) (p : ReadParams)
    (bad : Rows.of p = ok (.Err (.InvalidRequest,""))) :
    call d r p = ok (.Err (.InvalidRequest,"")) := by
  unfold call
  rw [inspect.read, format, bad]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def size (s : Session) : Size := match s.body with
  | .Live l => ⟨l.term.columns,l.term.lines,none,none⟩
  | .Parked p => ⟨p.cols,p.rows,none,none⟩

def response (s : Session) (t : Text) : Read :=
  let status := if s.exited_at.isSome then Status.Exited else
    match s.body with | .Live _ => .Running | .Parked _ => .Restored
  let (cursor,offset) := match s.body with
    | .Live l => (some (Cursor.mk l.term.pos.col l.term.pos.row), l.stream.bytes)
    | .Parked p => (none, p.offset)
  ⟨t.text,(size s).cols,(size s).rows,cursor,offset,status,t.truncated⟩

def finish (d : Calls) (r : Registry) (s : Session) (k : ReadKey)
    (content : Answer Text) : Result Reply := do
  match content with
  | .Err e => ok (.Err e)
  | .Ok t =>
    match d.encode (response s t) with
    | .Err _ => ok (.Err (.Internal, ""))
    | .Ok raw =>
      let str ← alloc.string.String.as_str raw.raw
      let n ← inspect.core.str.Str.len str
      let v ← Recent.insert keyEq r.reads k s.revision raw n
      ok (.Ok v)

def serve (d : Calls) (r : Registry) (s : Session) (k : ReadKey) (content : Answer Text) :
    Result Reply := do
  let hit ← Recent.get keyEq r.reads k s.revision
  match hit with
  | some v => ok (.Ok v)
  | none => finish d r s k content

def command (d : Calls) (s : Session) (f : ReadFormat) (scrollback budget : Std.Usize) :
    Answer Text :=
  match d.last s with
  | .Err e => .Err e
  | .Ok (v,gone) =>
    match d.replay (v.deref,size s,f,scrollback,budget) with
    | .Err e => .Err e
    | .Ok t => .Ok { t with truncated := t.truncated || gone }

def frozen (d : Calls) (f : std.fs.File) (rows : Rows) (fmt : ReadFormat) (budget : Std.Usize) :
    Answer Text :=
  match (if V2.Read.screenOnly (region rows) then f.screen else f.full) with
  | .Err _ => .Err (.Internal,"")
  | .Ok source => d.render (source.term,rows,fmt,budget)

def path (d : Calls) (r : Registry) (s : Session) (k : ReadKey)
    (scrollback budget : Std.Usize) : Result Reply :=
  if k.rows = .LastCommand then serve d r s k (command d s k.format scrollback budget)
  else
    match s.body with
    | .Live l => serve d r s k (d.render (l.term,k.rows,k.format,budget))
    | .Parked p =>
      match p.snapshot_path with
      | .Err _ => ok (.Err (.Internal,""))
      | .Ok f =>
        match f.stat with
        | .Err _ => ok (.Err (.Internal,""))
        | .Ok m =>
          let stamp : FileStamp := ⟨m.dev,m.ino,(m.seconds,m.nanos),m.length⟩
          serve d r s { k with file := some stamp } (frozen d f k.rows k.format budget)

theorem lookup (r : Registry) (p : ReadParams) (short : p.session.utf8ByteSize ≤ Std.U32.max)
    (id : r.id = p.session) :
    Registry.get r (toStr p.session short) =
      ok (match r.observed with | none => .Err (.NoSuchSession, "") | some s => .Ok s) := by
  simp [Registry.get, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
    id, short]
  cases r.observed <;> rfl

theorem missing (d : Calls) (r : Registry) (p : ReadParams) (rows : Rows)
    (short : p.session.utf8ByteSize ≤ Std.U32.max)
    (id : r.id = p.session) (absent : r.observed = none) (valid : Rows.of p = ok (.Ok rows))
    (frame : Std.Usize) (limit : proto.limits.cap r.config.limits.max_frame = ok frame) :
    call d r p = ok (.Err (.NoSuchSession,"")) := by
  have h := lookup r p short id
  rw [absent] at h
  unfold call
  rw [inspect.read, format, valid]
  simp [core.result.Result.Insts.CoreOpsTry.branch, limit, lift,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, short, h,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

variable (d : Calls) (r : Registry) (p : ReadParams) (s : Session)
    (short : p.session.utf8ByteSize ≤ Std.U32.max) (id : r.id = p.session) (found : r.observed = some s)
    (frame scroll : Std.Usize) (limit : proto.limits.cap r.config.limits.max_frame = ok frame)
    (lines : proto.limits.cap r.config.limits.scrollback = ok scroll)

def start (p : ReadParams) (rows : Rows) : ReadKey := ⟨p.session, rows, p.format.getD .Text, none⟩

set_option maxHeartbeats 1800000 in
include short id found limit lines in
theorem dispatch (rows : Rows) (valid : Rows.of p = ok (.Ok rows)) :
    call d r p = path d r s (start p rows) scroll (core.num.Usize.saturating_sub frame REPLY_MARGIN) := by
  have h := lookup r p short id
  rw [found] at h
  have string : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref p.session =
      ok (toStr p.session short) := by
    simp [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, short]
  unfold call
  rw [inspect.read, format, valid]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, limit, lift, bind_ok, decide_eq_true_eq,
    string, h, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    std.sync.poison.mutex.Mutex.lock, core.result.Result.unwrap,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref, ReadIndex.rows]
  cases rows <;> cases body : s.body <;>
    simp [path,start,body,serve,Session.live]
  all_goals
    simp [inspect.read.closure_3, keyEq, Session.size, Session.cursor, Session.status, body, command, Term.cols, Term.rows, Stream.offset,
      Stream.latest_seq, read.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LiveCursor.call_once,
      Term.cursor, bind_ok, blocking, invoke, inspect.core.mem.drop,
      read.closure_2.Insts.CoreOpsFunctionFnOnceTupleResultTextPairErrorCodeString.call_once,
      read.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultTextPairErrorCodeString.call_once,
      read.closure_3.Insts.CoreOpsFunctionFnOnceTupleResultFilePairErrorCodeString.call_once,
      read.closure_4.Insts.CoreOpsFunctionFnOnceTupleResultTextPairErrorCodeString.call_once, lines,
      std.path.PathBuf.Insts.CoreCloneClone.clone, std.fs.File.open, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
      core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once, internal,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      serde_json.value.RawValue.get, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      finish, response, size]
  all_goals
    cases exited : s.exited_at <;> simp
    all_goals
      first
      | congr 1; funext hit; cases hit <;> dsimp
      | split <;> rename_i pathEq <;> simp [pathEq,core.result.Result.Insts.CoreOpsTry.branch]
        rename_i f
        cases metaEq : f.stat <;>
          simp [FileStamp.of,std.fs.File.metadata,metaEq,core.result.Result.map_err,internal,
            core.result.Result.Insts.CoreOpsTry.branch,P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,std.fs.Metadata.len,
            std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.dev, std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ino,
            std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ctime, std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ctime_nsec]
        congr 1; funext hit; cases hit <;> dsimp
        simp [frozen, region, V2.Read.screenOnly, snapshot.decode_screen, snapshot.decode]
        try
          split <;> rename_i n
          guard_hyp n : _ = (0 : Nat)
          all_goals simp [n]
        all_goals first
        | cases f.screen <;> simp only [decodeTerm] <;> simp
        | cases f.full <;> simp only [decodeTerm] <;> simp
      try
        cases cl : d.last s <;> simp
        rename_i pair; rcases pair with ⟨bytes,gone⟩
        dsimp
      repeat' (split <;> rename_i eq <;> simp [eq])
      all_goals simp_all
      all_goals subst_vars; simp_all

def openFile (d : Calls) (path : std.path.PathBuf) (saved : Option FileStamp) :=
  blocking
    (inspect.read.closure_3.Insts.CoreOpsFunctionFnOnceTupleResultFilePairErrorCodeString
      (invoke d.last) (invoke d.render) (invoke d.replay) (invoke d.encode))
    (path,saved)

theorem writeback (d : Calls) (path : std.path.PathBuf) (saved : Option FileStamp) :
    match path with
    | .Err _ => openFile d path saved = ok (.Err (.Internal,""),path,saved)
    | .Ok f =>
      match f.stat with
      | .Err _ => openFile d path saved = ok (.Err (.Internal,""),path,saved)
      | .Ok m => ∃ k, openFile d path saved = ok (.Ok f,path,some k) ∧ file k = ReadIndex.metadata m := by
  cases path with
  | Err e =>
    simp [openFile,blocking,
      inspect.read.closure_3.Insts.CoreOpsFunctionFnOnceTupleResultFilePairErrorCodeString.call_once,
      std.fs.File.open, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once, internal]
    rfl
  | Ok f =>
    simp only
    have observed := ReadIndex.observed f
    cases h : f.stat <;> rw [h] at observed
    · obtain ⟨k,call,eq⟩ := observed
      refine ⟨k,?_,eq⟩
      simp [openFile,blocking,
        inspect.read.closure_3.Insts.CoreOpsFunctionFnOnceTupleResultFilePairErrorCodeString.call_once,
        std.fs.File.open, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
        core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,call]
      rfl
    · simp [openFile,blocking,
        inspect.read.closure_3.Insts.CoreOpsFunctionFnOnceTupleResultFilePairErrorCodeString.call_once,
        std.fs.File.open, std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
        core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,observed,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rfl

end
end ReadDispatch

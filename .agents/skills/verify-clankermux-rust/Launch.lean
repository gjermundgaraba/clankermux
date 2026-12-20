import V2.Launch
import MarkerFile
import Conn
import PublicationSources
import Launch.Funs

open Aeneas Aeneas.Std Result launch launch.proto.message V2.Launch
set_option maxHeartbeats 1000000

namespace LaunchCheck

def limits (l : launch.proto.limits.Limits) : V2.Limits :=
  ⟨l.max_frame.val, l.control_body.val, l.ring.val, l.input_queue.val,
   l.scrollback.val, l.continuation.val, l.label.val, l.text.val, l.markers.val,
   l.records.val, l.commands.val, l.page.val, l.hello_timeout.val, l.remove_grace.val,
   l.events.val, l.attachments.val⟩

def config (r : Registry) (socket : String) : V2.Launch.Config :=
  ⟨limits r.config.limits, r.config.shell.val, r.config.home, r.config.log_dir.isSome,
   r.config.preserve_env, r.inherited, socket⟩

def onExit : OnExit → V2.OnExit
  | .Keep => .keep
  | .Remove => .remove

def policy : SizePolicy → V2.Size.Policy
  | .Smallest => .smallest
  | .Fixed => .fixed
  | .Latest => .latest

def options (p : CreateParams) : Options :=
  ⟨p.label, p.cols.map (·.val), p.rows.map (·.val), p.on_exit.map onExit,
   p.size_policy.map policy⟩

theorem attributes (p : CreateParams) :
    (options p).label = p.label ∧ (options p).cols = p.cols.map UScalar.val ∧
    (options p).rows = p.rows.map UScalar.val ∧
    (options p).onExit = p.on_exit.map onExit ∧
    (options p).policy = p.size_policy.map policy ∧
    onExit .Keep = .keep ∧ onExit .Remove = .remove ∧ policy .Latest = .latest ∧
    policy .Fixed = .fixed ∧ policy .Smallest = .smallest := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def command (l : Launch) : Command := ⟨l.id, l.argv.val, l.cwd, l.env⟩

abbrev Fallible (T : Type) := Result (core.result.Result T (ErrorCode × String))

def code : ErrorCode → Option V2.ErrorCode
  | .InvalidRequest => some .invalidRequest
  | .LimitExceeded => some .limitExceeded
  | .Internal => some .internal
  | .NoSuchSession => some .noSuchSession
  | _ => none

def reports {T U : Type} (f : T → U) (actual : Fallible T) (expected : Except V2.ErrorCode U) : Prop :=
  match expected with
  | .ok u => ∃ v, actual = ok (.Ok v) ∧ f v = u
  | .error d => ∃ e msg, actual = ok (.Err (e,msg)) ∧ code e = some d

def fits (args : List String) (cwd : String) (env : Env) : Prop :=
  (args.map String.utf8ByteSize).sum ≤ Std.Usize.max ∧ cwd.utf8ByteSize ≤ Std.Usize.max ∧
  ∀ p ∈ env, p.1.utf8ByteSize ≤ Std.Usize.max ∧ p.2.utf8ByteSize ≤ Std.Usize.max

theorem utf8Length (s : String) : (utf8 s).length = s.utf8ByteSize := by
  simp [utf8, Aeneas.Std.ByteArray.length_toList]

def str (s : String) (h : s.utf8ByteSize ≤ Std.Usize.max) : Str :=
  .from (utf8 s) (by rwa [utf8Length])

theorem deref (s : String) (h : s.utf8ByteSize ≤ Std.Usize.max) :
    launch.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok (str s h) := by
  simp [launch.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, str, utf8Length, h]

theorem containsNul (s : String) (h : s.utf8ByteSize ≤ Std.Usize.max) :
    contains (str s h) (Char.ofNat 0) = ok (nul s) := by
  simp [contains, str, utf8, nul]
  rfl

theorem byteCount (xs : List String)
    (h : (xs.map String.utf8ByteSize).sum ≤ Std.Usize.max) :
    byteSum (check_command.closure.Insts.CoreOpsFunctionFnTupleShared0StringUsize.call ())
      xs = ok (xs.map String.utf8ByteSize).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hx : x.utf8ByteSize ≤ Std.Usize.max := by omega
    simp [byteSum, check_command.closure.Insts.CoreOpsFunctionFnTupleShared0StringUsize.call,
      alloc.string.String.len, checkedMk (show UScalar.inBounds .Usize x.utf8ByteSize by scalar_tac), ih (by omega)]

theorem words (xs : List String) (dir : String)
    (h : (xs.map String.utf8ByteSize).sum ≤ Std.Usize.max)
    (hd : dir.utf8ByteSize ≤ Std.Usize.max) :
    anyWord (check_command.closure_1.Insts.CoreOpsFunctionFnTupleShared0StrBool.call ())
      (str dir hd) xs = ok (xs.any nul || nul dir) := by
  induction xs with
  | nil => exact containsNul dir hd
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hx : x.utf8ByteSize ≤ Std.Usize.max := by omega
    rw [anyWord, deref x hx]
    have step : check_command.closure_1.Insts.CoreOpsFunctionFnTupleShared0StrBool.call ()
        (str x hx) = ok (nul x) := containsNul x hx
    simp [step, ih (by omega)]
    cases nul x <;> simp

theorem overrides (env : Env)
    (h : ∀ p ∈ env, p.1.utf8ByteSize ≤ Std.Usize.max ∧ p.2.utf8ByteSize ≤ Std.Usize.max) :
    env.anyM (check_command.closure_2.Insts.CoreOpsFunctionFnTuplePairShared0StringShared1StringBool.call ())
      = ok (env.any (fun (k,v) => nul k || nul v)) := by
  induction env with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨hk,hv⟩ := h (k,v) (by simp)
    specialize ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [List.anyM_cons]
    have step : check_command.closure_2.Insts.CoreOpsFunctionFnTuplePairShared0StringShared1StringBool.call ()
        (k,v) = ok (nul k || nul v) := by
      simp [check_command.closure_2.Insts.CoreOpsFunctionFnTuplePairShared0StringShared1StringBool.call,
        deref k hk, deref v hv]
      rw [show contains (str k hk) '\x00' = _ from containsNul k hk,
          show contains (str v hv) '\x00' = _ from containsNul v hv]
      cases nul k <;> simp
    rw [step,ih]
    cases hk : nul k <;> cases hv : nul v <;> simp [hk,hv] <;> rfl

theorem cap (i : Std.U64) :
    ∃ j, launch.proto.limits.cap i = ok j ∧ j.val = min i.val Std.Usize.max := markerCap i

theorem check (l : launch.proto.limits.Limits) (a : Slice String) (d : String) (e : Option Env)
    (h : fits a.val d (e.getD [])) :
    reports id (check_command a (str d h.2.1) e l)
      (match rejectCommand (limits l) a.val d (e.getD []) with
       | some err => .error err
       | none => .ok ()) := by
  obtain ⟨text, htext, vt⟩ := cap l.text
  obtain ⟨body, hbody, vb⟩ := cap l.control_body
  have size : core.str.Str.len (str d h.2.1) =
      ok (UScalar.ofNatCore d.utf8ByteSize (by have := h.2.1; scalar_tac) : Std.Usize) := by
    rw [core.str.Str.len]
    exact congrArg ok (UScalar.eq_of_val_eq (by simp [str, utf8Length]))
  have hw := words a.val d h.1 h.2.1
  have he := overrides (e.getD []) h.2.2
  have ha := byteCount a.val h.1
  simp [check_command, htext, hbody, size, bytes, strings, pairs, ha, he, hw,
    checkedSize, h.1, core.slice.Slice.is_empty, core.convert.IntoFrom.into,
    launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip, rejectCommand, limits,
    UScalar.lt_equiv, vt, vb, not_lt_of_ge h.1, not_lt_of_ge h.2.1, Bool.or_eq_true]
  split_ifs <;> simp [reports, code] <;> grind

theorem retainEnv (r : Registry) (e : Env) :
    retain Registry.prepare.closure_2.Insts.CoreOpsFunctionFnMutPairShared1StringShared2StringBool
      e r = ok (accepted true r.inherited e) := by
  unfold retain accepted
  induction e with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    simp [retainEntries, ih, List.filter_cons, lookup, core.option.Option.is_none,
      Registry.prepare.closure_2.Insts.CoreOpsFunctionFnMutPairShared1StringShared2StringBool.call_mut]

theorem copyShell (v : alloc.vec.Vec String) :
    alloc.vec.CloneVec.clone alloc.string.String.Insts.CoreCloneClone v = ok v := by
  have hs := Slice.clone_spec (s := v.slice)
    (clone := alloc.string.String.Insts.CoreCloneClone.clone) (by intros; rfl)
  cases h : Slice.clone alloc.string.String.Insts.CoreCloneClone.clone v.slice <;>
    simp_all [alloc.vec.CloneVec.clone]
  rw [← hs]

local macro "trySimp" : tactic => `(tactic|
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, reports])

theorem prepared (r : Registry) (socket : String) (a : Option (alloc.vec.Vec String))
    (d : Option String) (e : Option Env)
    (h : fits (a.getD r.config.shell).val (d.getD r.config.home) (e.getD [])) :
    reports (fun x => command x.1) (r.prepare a d e)
      (prepare (config r socket) r.stopping r.id (a.getD r.config.shell).val
        d (e.getD [])) := by
  let args := a.getD r.config.shell
  let dir := d.getD r.config.home
  have ha : core.option.Option.unwrap_or_else
      Registry.prepare.closure.Insts.CoreOpsFunctionFnOnceTupleVecString a r = ok args := by
    cases a with
    | none => exact copyShell r.config.shell
    | some _ => rfl
  have hd : core.option.Option.unwrap_or_else
      Registry.prepare.closure_1.Insts.CoreOpsFunctionFnOnceTupleString d r = ok dir := by
    cases d <;> rfl
  have he : launch.core.option.Option.unwrap_or_default
      (launch.alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault String String)
      e = ok (e.getD []) := by cases e <;> rfl
  have hp : (if r.config.preserve_env then
      retain Registry.prepare.closure_2.Insts.CoreOpsFunctionFnMutPairShared1StringShared2StringBool
        (e.getD []) r else ok (e.getD [])) =
      ok (accepted r.config.preserve_env r.inherited (e.getD [])) := by
    cases r.config.preserve_env <;> simp [retainEnv, accepted]
  have hc := check r.config.limits args.slice dir e h
  have dv : alloc.vec.Vec.deref args = args.slice := by
    apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl
  unfold Registry.prepare prepare config
  cases r.stopping
  · simp [ha, hd, he, hp, deref dir h.2.1, dv, core.option.Option.as_ref,
      alloc.string.String.Insts.CoreCloneClone.clone]
    change reports (fun p : Launch × Unit => command p.1) _ (match rejectCommand (limits r.config.limits) args.slice.val dir (e.getD []) with
      | some err => .error err | none => .ok ⟨r.id,args.val,dir,accepted r.config.preserve_env r.inherited (e.getD [])⟩)
    cases hx : rejectCommand (limits r.config.limits) args.slice.val dir (e.getD []) with
    | none =>
      simp only [hx, reports] at hc
      obtain ⟨⟨⟩, hc,_⟩ := hc
      rw [hc]
      trySimp
      rfl
    | some err =>
      simp only [hx, reports] at hc
      obtain ⟨x,msg,hc,heq⟩ := hc
      rw [hc]
      trySimp
      exact heq
  · simp [reports, code, core.convert.IntoFrom.into,
      launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip]

theorem loginFallback (shell home : String) (sv : core.result.Result String Unit) (hv : Option String) :
    fallback shell home sv hv = ok (V2.Launch.login shell home (match sv with
      | .Ok x => some x | .Err _ => none) hv) := by
  cases sv <;> cases hv <;>
    simp [fallback, launch.alloc.string.String.is_empty, V2.Launch.login, core.option.Option.map_or_else,
      core.result.Result.unwrap_or_else, fallback.closure_1.Insts.CoreOpsFunctionFnOnceTuplePathBuf.call_once,
      fallback.closure.Insts.CoreOpsFunctionFnOnceTupleTupleString.call_once,
      core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip,
      std.path.PathBuf.Insts.CoreConvertFromShared0T.from, Str.Insts.CoreConvertAsRefOsStr.as_ref,
      P.Insts.CoreOpsFunctionFnOnceTupleStringPathBuf.call_once,
      std.path.PathBuf.Insts.CoreConvertFromString.from]
  all_goals split_ifs <;> simp

theorem create (r : Registry) (socket : String) (p : CreateParams)
    (h : fits (p.argv.getD r.config.shell).val (p.cwd.getD r.config.home) (p.env.getD [])) :
    reports (fun x => (command x.1, options x.2)) (r.create p)
      ((admit (config r socket) r.stopping r.id
        (.create (p.argv.map (·.val)) (options p)) p.cwd (p.env.getD [])).map
        (fun c => (c, options p))) := by
  have hp := prepared r socket p.argv p.cwd p.env h
  have arg : (p.argv.map (·.val)).getD r.config.shell.val = (p.argv.getD r.config.shell).val := by
    cases p.argv <;> rfl
  simp [Registry.create, admit, Request.kind, Request.arguments, Kind.managed,
    core.option.Option.take, arg, config]
  unfold config at hp
  cases hx : prepare _ _ _ _ _ _ with
  | ok c =>
    rw [hx] at hp
    obtain ⟨⟨l,⟨⟩⟩,hl,hc⟩ := hp
    rw [hl]
    trySimp
    exact congrArg (fun x => (x, options p)) hc
  | error err =>
    rw [hx] at hp
    obtain ⟨x,msg,hl,hx⟩ := hp
    rw [hl]
    trySimp
    exact hx

theorem run (r : Registry) (socket : String) (p : RunParams)
    (h : fits p.argv.val (p.cwd.getD r.config.home) (p.env.getD []))
    (hd : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max) :
    reports (fun x => (command x.1, commandKind x.2.1, x.2.2.val)) (r.run p)
      ((admit (config r socket) r.stopping r.id
        (.run p.argv.val p.interactive) p.cwd (p.env.getD [])).map
        (fun c => (c, commandKind p.interactive, utf8 (r.config.log_dir.getD "")))) := by
  have hp := prepared r socket (some p.argv) p.cwd p.env h
  have hm : (commandKind p.interactive).managed = true := by cases p.interactive <;> rfl
  simp [Registry.run, admit, Request.kind, Request.arguments, hm]
  cases hg : r.config.log_dir with
  | none =>
    simp [config, hg, core.option.Option.as_deref, core.option.Option.ok_or_else,
      Registry.run.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
      core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Except.map, reports, code]
  | some path =>
    have hd' := hd path (by simp [hg])
    have hg' : (config r socket).logging = true := by simp [config, hg]
    simp [hg', core.option.Option.as_deref, deref path hd', core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases hx : prepare (config r socket) r.stopping r.id p.argv.val p.cwd (p.env.getD []) with
    | ok c =>
      simp only [Option.getD_some, hx, reports] at hp
      obtain ⟨⟨l,⟨⟩⟩,hl,hc⟩ := hp
      rw [hl]
      trySimp
      simpa [Except.map, str] using congrArg (fun x => (x, commandKind p.interactive, utf8 path)) hc
    | error err =>
      simp only [Option.getD_some, hx, reports] at hp
      obtain ⟨x,msg,hl,heq⟩ := hp
      rw [hl]
      trySimp
      exact heq

def ioKind : launch.core.io.error.ErrorKind → SpawnError
  | .NotFound => .notFound
  | .PermissionDenied => .permissionDenied
  | .NotADirectory => .notADirectory
  | _ => .other

theorem spawnFailure (a : Slice String) (k : launch.core.io.error.ErrorKind) :
    ∃ e msg, spawn_error a k () = ok (e,msg) ∧ code e = some (ioKind k).code := by
  cases k <;> simp [spawn_error, ioKind, SpawnError.code, launch.internal, alloc.string.ToString.Blanket.to_string, code, core.fmt.rt.Argument.new_debug,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, launch.alloc.fmt.format, core.hint.must_use,
    core.fmt.rt.Argument, core.fmt.Arguments]

theorem spawned (l : launch.Launch) (interactive engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind) :
    reports id (launch.spawn l interactive engine failure)
      (if interactive && !engine then .error .internal else
        match failure with
        | some k => .error (ioKind k).code
        | none => .ok ()) := by
  cases interactive <;> cases engine <;> cases failure <;>
    simp [launch.spawn, spawn_result, core.convert.IntoFrom.into,
      launch.core.io.error.Error.Insts.CoreConvertFromErrorKind.from,
      core.result.Result.map_err, launch.P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once,
      launch.internal, alloc.string.ToString.Blanket.to_string, reports, code,
      launch.spawn.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorKindErrorPairErrorCodeString.call_once,
      launch.spawn.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairErrorKindErrorPairErrorCodeString.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals
    rename_i k
    obtain ⟨e, msg, actual, mapped⟩ := spawnFailure (alloc.vec.Vec.deref l.argv) k
    simp [actual]
    exact mapped

theorem screenWriter (s : Std.U64) (b old : Bool) :
    let output := if b then runner.Output.Terminal ⟨s⟩ else .Pipe ()
    let k := commandKind b
    runner.screen output old =
      ok (if k.terminal then some s else none, if k.terminal then k.managed else old) := by
  cases b <;> simp [runner.screen, commandKind, Kind.terminal, Kind.managed,
    core.clone.impls.CloneU64.clone, lift]

def put (k v : String) (env : Env) := (k,v) :: env.filter (fun p => p.1 != k)

theorem getPut (k v keyName : String) (env : Env) :
    (put k v env).lookup keyName = if keyName = k then some v else env.lookup keyName := by
  by_cases h : keyName = k
  · subst keyName; simp [put]
  simp [put, List.lookup_cons, h, beq_eq_false_iff_ne.mpr h]
  induction env with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨key,value⟩ := p
    by_cases hk : key = k
    · subst key
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih]
    · simp [List.lookup_cons, hk, ih]

def ptyEnv (id socket : String) (env : Env) :=
  put "CLANKERMUX_SOCKET" socket (put "CLANKERMUX_SESSION" id
    (put "TERM" ((env.lookup "TERM").getD "xterm-ghostty") env))

theorem ptyNames (l : Launch) (socket keyName : String) (kind : Kind) (h : kind.terminal) :
    (ptyEnv l.id socket l.env).lookup keyName = additions socket (command l) kind keyName := by
  simp only [ptyEnv, getPut, additions, command, h, ↓reduceIte]
  split_ifs <;> grind

abbrev Terminal := String × Std.U16 × Std.U16 × Env × alloc.vec.Vec String × String × OnExit × SizePolicy

def project : Terminal → Screen × Env × List String × String
  | (label, cols, rows, env, argv, cwd, x, p) =>
      (⟨label, ⟨cols.val, rows.val⟩, onExit x, policy p⟩, env, argv.val, cwd)

theorem terminal (l : Launch) (p : CreateParams) (lim : launch.proto.limits.Limits) (socket : String)
    (h : (p.label.getD "").utf8ByteSize ≤ Std.Usize.max) :
    reports project (launch.terminal l p lim socket)
      ((screen (limits lim) (options p)).map
        (fun s => (s, ptyEnv l.id socket l.env, l.argv.val, l.cwd))) := by
  obtain ⟨n,hn,vn⟩ := cap lim.label
  have label : launch.core.option.Option.unwrap_or_default
      alloc.string.String.Insts.CoreDefaultDefault p.label = ok (p.label.getD "") := by
    cases p.label <;> rfl
  have fallback (T : Type) (o : Option T) (v : T) :
      core.option.Option.unwrap_or o v = o.getD v := by cases o <;> rfl
  have comp (T U : Type) (f : T → U) (o : Option T) (d : T) :
      (o.map f).getD (f d) = f (o.getD d) := by cases o <;> rfl
  have cols := comp _ _ (fun n : Std.U16 => n.val) p.cols 80#u16
  have rows := comp _ _ (fun n : Std.U16 => n.val) p.rows 24#u16
  have x := comp _ _ onExit p.on_exit .Remove
  have y := comp _ _ policy p.size_policy .Latest
  change (p.cols.map _).getD 80 = _ at cols
  change (p.rows.map _).getD 24 = _ at rows
  change (p.on_exit.map _).getD V2.OnExit.remove = _ at x
  change (p.size_policy.map _).getD V2.Size.Policy.latest = _ at y
  simp [launch.terminal, label, alloc.string.String.len, checkedMk (show UScalar.inBounds .Usize (p.label.getD "").utf8ByteSize by scalar_tac), hn, UScalar.lt_equiv,
    vn, not_lt_of_ge h, fallback, lift, options, screen, limits, cols, rows, x, y, check_size,
    core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip,
    alloc.string.String.Insts.CoreCloneClone.clone]

  have hv (a b : Std.U16) : V2.Size.valid ⟨a.val,b.val⟩ ↔
      a ≠ 0#u16 ∧ b ≠ 0#u16 := by
    simp only [V2.Size.valid]
    constructor <;> intro h <;> scalar_tac
  simp only [hv]
  split_ifs <;>
    simp [reports, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Except.map, code, alloc.collections.btree.map.BTreeMap.entry,
      alloc.collections.btree.map.entry.Entry.or_insert_with,
      launch.alloc.collections.btree.map.BTreeMap.insert, ptyEnv, put, project]
  all_goals try grind
  cases List.lookup "TERM" l.env <;>
    simp [Bool.and_assoc, terminal.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip]

theorem route (p : RunParams) (l : Launch) (h : l.cwd.utf8ByteSize ≤ Std.Usize.max) :
    launch.route p l = ok (if (commandKind p.interactive).terminal then
      .Terminal (l, ⟨none,none,none,none,none,none,none,none⟩)
      else .Pipe (l.argv, ⟨str l.cwd h⟩, l.env)) := by
  have dv : alloc.vec.Vec.deref l.argv = l.argv.slice := by
    apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl
  unfold launch.route
  cases p.interactive <;>
    simp [commandKind, Kind.terminal, CreateParams.Insts.CoreDefaultDefault.default,
      launch.core.option.Option.Insts.CoreDefaultDefault.default, pipe, dv,
      alloc.string.String.Insts.CoreConvertAsRefStr.as_ref, deref l.cwd h]

theorem launchRun (r : Registry) (socket : String) (p : RunParams)
    (h : fits p.argv.val (p.cwd.getD r.config.home) (p.env.getD []))
    (hd : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max)
    (cmd : Command)
    (admitted : admit (config r socket) r.stopping r.id (.run p.argv.val p.interactive)
      p.cwd (p.env.getD []) = .ok cmd) :
    ∃ l flag dir, r.run p = ok (.Ok (l,flag,dir)) ∧ command l = cmd ∧ flag = p.interactive ∧
      if p.interactive then
        ∃ opts, launch.route p l = ok (.Terminal (l, opts)) ∧
          ∃ desc, launch.terminal l opts r.config.limits socket = ok (.Ok desc) ∧
            project desc = (⟨"",⟨80,24⟩,.remove,.latest⟩, ptyEnv cmd.id socket cmd.additions,
              cmd.argv,cmd.cwd)
      else
        ∃ argv path env, launch.route p l = ok (.Pipe (argv,path,env)) ∧
          argv.val = cmd.argv ∧ path.val = utf8 cmd.cwd ∧ env = cmd.additions := by
  have hp := run r socket p h hd
  rw [admitted] at hp
  obtain ⟨⟨l,flag,dir⟩,hr,ht⟩ := hp
  obtain ⟨hc,hk⟩ := Prod.mk.inj ht
  have hk := (Prod.mk.inj hk).1
  have hf : flag = p.interactive := by
    change commandKind flag = commandKind p.interactive at hk
    exact (show Function.Injective commandKind by intro a b; cases a <;> cases b <;> simp [commandKind]) hk
  refine ⟨l,flag,dir,hr,hc,hf,?_⟩
  have hw : l.cwd.utf8ByteSize ≤ Std.Usize.max := by
    have hcwd := (V2.Launch.cwdOfAdmission _ _ _ _ _ _ _ admitted).1
    rw [← hc] at hcwd
    change l.cwd = _ at hcwd
    rw [hcwd]; exact h.2.1
  have hr := route p l hw
  cases hb : p.interactive with
  | true =>
    let opts : CreateParams := ⟨none,none,none,none,none,none,none,none⟩
    have ht := terminal l opts r.config.limits socket (by simp [opts])
    rw [show options opts = {} by rfl, defaultScreen] at ht
    simp [hb, commandKind, Kind.terminal] at hr
    simp only [↓reduceIte]
    obtain ⟨v,hv,hp⟩ := ht
    exact ⟨opts,hr,v,hv,by rw [← hc]; exact hp⟩
  | false =>
    simp [hb, commandKind, Kind.terminal] at hr
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_,_,_,hr,by rw [← hc]; rfl,by rw [← hc]; simp [command, str, alloc.vec.Vec.val],by rw [← hc]; rfl⟩

theorem launchCreate (r : Registry) (socket : String) (p : CreateParams)
    (h : fits (p.argv.getD r.config.shell).val (p.cwd.getD r.config.home) (p.env.getD []))
    (label : (p.label.getD "").utf8ByteSize ≤ Std.Usize.max) (cmd : Command)
    (admitted : admit (config r socket) r.stopping r.id (.create (p.argv.map (·.val)) (options p))
      p.cwd (p.env.getD []) = .ok cmd) :
    ∃ l opts, r.create p = ok (.Ok (l,opts)) ∧ command l = cmd ∧
      reports project (launch.terminal l opts r.config.limits socket)
        ((screen (limits r.config.limits) (options p)).map
          (fun s => (s, ptyEnv cmd.id socket cmd.additions, cmd.argv, cmd.cwd))) := by
  have hp := create r socket p h
  rw [admitted] at hp
  obtain ⟨⟨l,opts⟩,hr,ht⟩ := hp
  obtain ⟨hc,ho⟩ := Prod.mk.inj ht
  have hl : opts.label = p.label := congrArg Options.label ho
  have hv := terminal l opts r.config.limits socket (by rw [hl]; exact label)
  rw [ho] at hv
  exact ⟨l,opts,hr,hc,by rw [← hc]; exact hv⟩

def describe : std.process.Stdio → Descriptor
  | .nullDevice => .nullInput
  | .writer fd => .writer fd
  | .slave fd => .slave fd

def attached (c : descriptors.Command) : Option (Descriptor × Descriptor × Descriptor) :=
  match c.input, c.out, c.err with
  | some i, some o, some e => some (describe i, describe o, describe e)
  | _, _, _ => none

theorem plainStdio (c : descriptors.Command) (writer : Nat) :
    ∃ d, descriptors.plain c writer = ok (.Ok d) ∧
      attached d = some (Stdio.eofMergedPipe.descriptors writer) ∧ d.kill = true := by
  simp [descriptors.plain, std.process.Stdio.null, std.io.pipe.PipeWriter.try_clone,
    core.result.Result.Insts.CoreOpsTry.branch, descriptors.Command.stdin,
    descriptors.Command.stdout, descriptors.Command.stderr, descriptors.Command.kill_on_drop,
    core.convert.IntoFrom.into, std.process.Stdio.Insts.CoreConvertFromPipeWriter.from]
  rfl

theorem terminalStdio (c : descriptors.Command) (slave : Nat) (s : Screen) :
    ∃ d, descriptors.terminal c slave = ok (.Ok d) ∧
      attached d = some ((Stdio.controllingPty s).descriptors slave) := by
  simp [descriptors.terminal, std.os.fd.owned.OwnedFd.try_clone,
    core.result.Result.Insts.CoreOpsTry.branch, descriptors.Command.stdin,
    descriptors.Command.stdout, descriptors.Command.stderr, core.convert.IntoFrom.into,
    std.process.Stdio.Insts.CoreConvertFromOwnedFd.from]
  rfl

theorem winsize (cols rows : Std.U16) :
    launch.size cols rows = ok ⟨rows,cols,0#u16,0#u16⟩ := by rfl

theorem parking (s : Std.U64) (k : Kind) :
    (do
      let session ← blank
      let (shared,managed) ← match k with
        | .create => ok (some s, session.managed)
        | .plain => runner.screen (.Pipe ()) session.managed
        | .interactive => runner.screen (.Terminal ⟨s⟩) session.managed
      match shared with
      | none => ok false
      | some _ => park ⟨managed⟩ false) = ok k.parkable := by
  cases k <;> simp [blank, runner.screen, park, core.clone.impls.CloneU64.clone, lift,
    Kind.parkable, Kind.managed, Kind.terminal]

theorem defaults (pw : Option (String × String)) (sv : core.result.Result String Unit)
    (hv : Option String) :
    let user := pw.getD ("","")
    let pair := V2.Launch.login user.1 user.2 (match sv with | .Ok s => some s | .Err _ => none) hv
    ∃ c, launch.login pw sv hv = ok c ∧ c.shell.val = [pair.1] ∧ c.home = pair.2 ∧
      c.log_dir = none ∧ c.preserve_env = false := by
  dsimp only
  have dep : launch.core.option.Option.unwrap_or_default
      (launch.Pair.Insts.CoreDefaultDefault alloc.string.String.Insts.CoreDefaultDefault
        alloc.string.String.Insts.CoreDefaultDefault) pw = ok (pw.getD ("","")) := by
    cases pw <;> simp [launch.core.option.Option.unwrap_or_default,
      Pair.Insts.CoreDefaultDefault.default, alloc.string.String.Insts.CoreDefaultDefault.default]
  simp [launch.login, dep, loginFallback, lift, alloc.slice.Slice.into_vec]
  obtain ⟨u,d⟩ := pw.getD ("","")
  cases sv <;> simp [V2.Launch.login, alloc.vec.Vec.val, Std.Array.to_slice]

theorem splitProgram (a : Slice String) :
    (a.val = [] ∧ program a = ok (.Err ())) ∨
    ∃ exe rest, program a = ok (.Ok (exe,rest)) ∧ exe :: rest.val = a.val := by
  unfold program core.slice.Slice.split_first
  split <;> simp [core.option.Option.ok_or_else,
    program.closure.Insts.CoreOpsFunctionFnOnceTupleTuple.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, *]

structure Receipt where
  session : String
  command : Option Bool
  log : Option String
  file : Option launch.File

def receiptOf (x : V2.Launch.Start) (file : Std.U64) : Receipt :=
  ⟨x.cmd.id, match x.kind with
    | .create => none
    | .interactive => some true
    | .plain => some false,
    x.log, x.log.map (fun _ => ⟨file,true⟩)⟩

open entry.journal.publication (Pending)

structure Resources where
  state : lifecycle.State
  events : Pending
  handle : Std.U64
  snapshot : Std.U64 → entry.proto.message.Session
  token : lifecycle.CancellationToken
  watch : Std.U64

def enroll (r : Resources) (receipt : Receipt) : Result (lifecycle.State × Pending) := do
  match receipt.command with
  | none =>
    let session := r.snapshot r.handle
    let state ← lifecycle.register r.state ⟨session.id⟩ r.handle
    let (_, events) ← r.events.register session
    ok (state, events)
  | some b =>
    let output := if b then runner.Output.Terminal ⟨r.handle⟩ else .Pipe ()
    let session ← blank
    let (screen, _) ← runner.screen output session.managed
    let state ← lifecycle.register_command r.state receipt.session screen r.token ⟨none, r.watch⟩
    let events ← r.events.command (screen.map r.snapshot)
    ok (state, events)

def publish (r : Resources) (call : Fallible Receipt) :
    Result (core.result.Result Receipt (ErrorCode × String) × lifecycle.State × Pending) := do
  let result ← call
  match result with
  | .Err e => ok (.Err e, r.state, r.events)
  | .Ok receipt => do
    let (state, events) ← enroll r receipt
    ok (.Ok receipt, state, events)

def published (r : Resources) (call : Fallible Receipt)
    (expected : Except V2.ErrorCode Start) (file : Std.U64) : Prop :=
  match expected with
  | .error err =>
      register (.error err) r.handle.val r.token.key.val r.watch.val r.token.cancelled = none ∧
      ∃ code' msg,
      publish r call = ok (.Err (code', msg), r.state, r.events) ∧ code code' = some err
  | .ok x => ∀ (fits : x.cmd.id.toByteArray.size ≤ Std.U32.max),
      (x.kind.terminal → (r.snapshot r.handle).id = x.cmd.id) →
      let key := toStr x.cmd.id fits
      let view := if x.kind.terminal then some (Pages.project (r.snapshot r.handle)) else none
      ∃ next events, publish r call = ok (.Ok (receiptOf x file), next, events) ∧
        Life.unchanged r.state next key ∧
        register (.ok x) r.handle.val r.token.key.val r.watch.val r.token.cancelled =
          some (x.cmd.id, Life.slot (next.sessions key)) ∧
        Life.lookup next key (visible x.kind r.handle.val) ∧
        events.items.map Publication.project =
          r.events.items.map Publication.project ++ V2.Publication.creation view

theorem registration (r : Resources) (call : Fallible Receipt)
    (expected : Except V2.ErrorCode Start) (file : Std.U64)
    (result : reports id call (expected.map fun x => receiptOf x file)) :
    published r call expected file := by
  cases expected with
  | error err =>
    obtain ⟨e,msg,actual,mapped⟩ := result
    exact ⟨rfl,e,msg,by simp [publish, actual],mapped⟩
  | ok x =>
    obtain ⟨receipt,actual,same⟩ := result
    change receipt = receiptOf x file at same
    subst receipt
    intro fits aligned key view
    obtain ⟨events,created,announced,added,hidden,empty⟩ :=
      Publication.created r.events (r.snapshot r.handle)
    cases hk : x.kind with
    | create =>
      have ident := aligned (by rw [hk]; rfl)
      obtain ⟨next,reg,unchanged,stored,seen⟩ := Life.registerScreen r.state x.cmd.id r.handle fits
      refine ⟨next,events,?_,unchanged,?_,seen,?_⟩
      · simp [publish, actual, enroll, receiptOf, hk, created, ident, reg]
      · simp [register, hk, allocation, key, stored]
      · simpa [view, hk, Kind.terminal] using added
    | interactive =>
      obtain ⟨next,reg,unchanged,stored,seen⟩ :=
        Life.registerCommand r.state x.cmd.id (some r.handle) r.token r.watch fits
      refine ⟨next,events,?_,unchanged,?_,seen,?_⟩
      · simp [publish, actual, enroll, receiptOf, hk, reg, blank, runner.screen,
          core.clone.impls.CloneU64.clone, lift, announced]
      · simp [register, hk, allocation, key, stored]
      · simpa [view, hk, Kind.terminal] using added
    | plain =>
      obtain ⟨next,reg,unchanged,stored,seen⟩ :=
        Life.registerCommand r.state x.cmd.id none r.token r.watch fits
      refine ⟨next,r.events,?_,unchanged,?_,seen,?_⟩
      · simp [publish, actual, enroll, receiptOf, hk, reg, blank, runner.screen, hidden]
      · simp [register, hk, allocation, key, stored]
      · simpa [view, hk, Kind.terminal] using empty

def issue (l : launch.Launch) (dir : launch.log.Directory) (interactive engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind) : Fallible Receipt := do
  let r ← launch.started l dir interactive engine failure
  match r with
  | .Err e => ok (.Err e)
  | .Ok (reply, log) => ok (.Ok ⟨reply.session, some interactive, some reply.log, some log⟩)

theorem started (l : launch.Launch) (dir : marker.env.Path) (path : String) (file : Std.U64)
    (interactive engine : Bool) (failure : Option launch.core.io.error.ErrorKind)
    (h : l.id.utf8ByteSize ≤ Std.Usize.max) :
    let opened := dir.create (str l.id h) (toStr ".log") 0#usize
    reports id (issue l (dir, path, file) interactive engine failure)
      (if !opened || (interactive && !engine) then .error .internal else
        match failure with
        | some k => .error (ioKind k).code
        | none => .ok ⟨l.id, some interactive, some path, some ⟨file, true⟩⟩) := by
  intro opened
  have launchCall := spawned l interactive engine failure
  simp [issue, launch.started, launch.log.create, alloc.string.String.Insts.CoreCloneClone.clone,
    deref l.id h, MarkerFile.create, tempfile.NamedTempFile.path, keep_log, Life.retain]
  cases flag : opened <;>
    simp [opened, flag, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      launch.P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once,
      launch.internal, alloc.string.ToString.Blanket.to_string]
  · exact ⟨_,_,rfl,rfl⟩
  cases interactive <;> cases engine <;> cases failure <;>
    simp [reports] at launchCall ⊢
  all_goals
    first
    | obtain ⟨_,⟨_,call⟩,eq⟩ := launchCall
      simp [call, eq]
    | obtain ⟨_,call⟩ := launchCall
      simp [call]

def runResponse (r : launch.Registry) (p : RunParams) (dirs : List Std.U8 → launch.log.Directory)
    (engine : Bool) (failure : Option launch.core.io.error.ErrorKind) : Fallible Receipt := do
  let result ← r.run p
  match result with
  | .Ok (l, flag, dir) => issue l (dirs dir.val) flag engine failure
  | .Err err => ok (.Err err)

theorem response (r : launch.Registry) (socket : String) (p : RunParams)
    (dirs : List Std.U8 → launch.log.Directory) (engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind)
    (h : fits p.argv.val (p.cwd.getD r.config.home) (p.env.getD []))
    (hd : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max)
    (bound : r.id.utf8ByteSize ≤ Std.Usize.max) :
    let req := Request.run p.argv.val p.interactive
    let dir := dirs (utf8 (r.config.log_dir.getD ""))
    let opened := dir.1.create (str r.id bound) (toStr ".log") 0#usize
    let io : Observations := ⟨if opened then some dir.2.1 else none, engine, failure.map ioKind⟩
    ∀ supplies, published supplies (runResponse r p dirs engine failure)
      (start (config r socket) r.stopping r.id req p.cwd (p.env.getD []) io) dir.2.2 := by
  intro req dir opened io supplies
  apply registration
  have prep := run r socket p h hd
  cases outcome : admit (config r socket) r.stopping r.id req p.cwd (p.env.getD []) with
  | error err =>
    rw [outcome] at prep
    obtain ⟨e, msg, actual, codeEq⟩ := prep
    simp [runResponse, actual, start, outcome, reports, Except.map, Bind.bind, Except.bind, codeEq]
  | ok cmd =>
    rw [outcome] at prep
    obtain ⟨⟨l, flag, d⟩, hr, pair⟩ := prep
    obtain ⟨hc, rest⟩ := Prod.mk.inj pair
    obtain ⟨hk, hd'⟩ := Prod.mk.inj rest
    change d.val = utf8 (r.config.log_dir.getD "") at hd'
    have hf : flag = p.interactive :=
      (show Function.Injective commandKind by intro a b; cases a <;> cases b <;> simp [commandKind]) hk
    subst flag
    have idEq := (cwdOfAdmission _ _ _ _ _ _ _ outcome).2
    have same : l.id = r.id := (congrArg Command.id hc).trans idEq
    have logged : (config r socket).logging = true := by
      have adm := outcome
      cases test : (config r socket).logging
      · cases b : p.interactive <;>
          simp [req, b, admit, Request.kind, commandKind, Kind.managed, test] at adm
      · rfl
    have issued := started l dir.1 dir.2.1 dir.2.2 p.interactive engine failure (by rw [same]; exact bound)
    simp only [same] at issued
    simp only [runResponse, hr, start, outcome, io, logged]
    cases success : opened <;> cases b : p.interactive <;> cases engine <;> cases failure <;>
      simp [opened, success, req, b, Request.kind, commandKind, Kind.terminal, Request.options,
        defaultScreen, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, receiptOf, idEq] at issued ⊢
    all_goals rw [hd']; exact issued

private def onSuccess {α β : Type} (a : Fallible α) (next : α → Fallible β) : Fallible β := do
  let result ← a
  match result with
  | .Err e => ok (.Err e)
  | .Ok x => next x

def createResponse (r : launch.Registry) (socket : String) (p : CreateParams)
    (dirs : String → launch.log.Directory) (engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind) : Fallible Receipt :=
  onSuccess (r.create p) fun (l, opts) =>
  onSuccess (launch.may_log l (r.config.log_dir.map dirs)) fun temp =>
  onSuccess (launch.terminal l opts r.config.limits socket) fun _ =>
  onSuccess (launch.spawn l true engine failure) fun _ => do
    let file ← launch.kept_or_none temp
    ok (.Ok ⟨l.id, none, temp.map Prod.fst, file⟩)

private theorem optionalLog (l : launch.Launch) (dir : Option launch.log.Directory)
    (h : l.id.utf8ByteSize ≤ Std.Usize.max) :
    let path := dir.bind (fun d =>
      if d.1.create (str l.id h) (toStr ".log") 0#usize then some d.2.1 else none)
    let file := (dir.map (·.2.2)).getD 0#u64
    if dir.isSome && path.isNone then reports id (launch.may_log l dir) (.error .internal)
    else ∃ temp, launch.may_log l dir = ok (.Ok temp) ∧ temp.map Prod.fst = path ∧
      launch.kept_or_none temp = ok (path.map (fun _ => ⟨file, true⟩)) := by
  cases dir with
  | none => simp [launch.may_log, launch.kept_or_none, core.option.Option.map,
      launch.core.option.OptionResult.transpose, core.result.Result.Insts.CoreOpsTry.branch]
  | some d =>
    cases flag : d.1.create (str l.id h) (toStr ".log") 0#usize <;>
      simp [launch.may_log, launch.log.create, deref l.id h, MarkerFile.create, flag,
        core.option.Option.map, launch.core.option.OptionResult.transpose,
        may_log.closure.Insts.CoreOpsFunctionFnOnceTupleShared0DirectoryResultNamedTempFileError.call_once,
        launch.kept_or_none, keep_log, Life.retain,
        launch.P.Insts.CoreOpsFunctionFnOnceTupleNamedTempFileFile.call_once,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        launch.P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once,
        launch.internal, alloc.string.ToString.Blanket.to_string, reports, code]

theorem createResult (r : launch.Registry) (socket : String) (p : CreateParams)
    (dirs : String → launch.log.Directory) (engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind)
    (h : fits (p.argv.getD r.config.shell).val (p.cwd.getD r.config.home) (p.env.getD []))
    (label : (p.label.getD "").utf8ByteSize ≤ Std.Usize.max)
    (bound : r.id.utf8ByteSize ≤ Std.Usize.max) :
    let req := Request.create (p.argv.map (·.val)) (options p)
    let dir := r.config.log_dir.map dirs
    let path := dir.bind (fun d =>
      if d.1.create (str r.id bound) (toStr ".log") 0#usize then some d.2.1 else none)
    let io : Observations := ⟨path, engine, failure.map ioKind⟩
    let file := (dir.map (·.2.2)).getD 0#u64
    ∀ supplies, published supplies (createResponse r socket p dirs engine failure)
      (start (config r socket) r.stopping r.id req p.cwd (p.env.getD []) io) file := by
  intro req dir path io file supplies
  apply registration
  cases admitted : admit (config r socket) r.stopping r.id req p.cwd (p.env.getD []) with
  | error err =>
    have prep := create r socket p h
    rw [admitted] at prep
    obtain ⟨e, msg, actual, mapped⟩ := prep
    simp [createResponse, onSuccess, actual, start, admitted, reports, Except.map, Bind.bind,
      Except.bind, mapped]
  | ok cmd =>
    obtain ⟨l, opts, actual, hc, screenResult⟩ := launchCreate r socket p h label cmd admitted
    have same : l.id = r.id :=
      (congrArg Command.id hc).trans (cwdOfAdmission _ _ _ _ _ _ _ admitted).2
    have logged : (config r socket).logging = dir.isSome := by simp [config, dir]
    have opened := optionalLog l dir (by rw [same]; exact bound)
    simp only [same] at opened
    simp only [createResponse, onSuccess, actual, start, admitted, io, logged]
    rw [show r.config.log_dir.map dirs = dir from rfl]
    cases failed : dir.isSome && path.isNone with
    | true =>
      dsimp only [path] at failed
      simp only [failed, ↓reduceIte] at opened
      obtain ⟨e, msg, bad, mapped⟩ := opened
      simp [bad, mapped, reports, Except.map, Bind.bind, Except.bind]
    | false =>
      dsimp only [path] at failed
      simp only [failed, Bool.false_eq_true, ↓reduceIte] at opened
      obtain ⟨temp, made, pathEq, kept⟩ := opened
      cases checked : screen (limits r.config.limits) (options p) with
      | error err =>
        rw [checked] at screenResult
        obtain ⟨e, msg, bad, mapped⟩ := screenResult
        simp [made, bad, mapped, reports, req, Request.kind, Request.options, Kind.terminal,
          config, checked, Except.map, Bind.bind, Except.bind]
      | ok s =>
        rw [checked] at screenResult
        obtain ⟨v, valid, _⟩ := screenResult
        have sp := spawned l true engine failure
        simp [made, valid]
        cases engine <;> cases failure <;>
          simp [config, req, Request.kind, Request.options, Kind.terminal, checked, reports,
            Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, receiptOf] at sp ⊢
        all_goals try
          obtain ⟨e, ⟨msg, bad⟩, mapped⟩ := sp
          simp [bad, mapped]
        obtain ⟨_, hs⟩ := sp
        have pathIf : (if dir.isSome then path else none) = path := by
          dsimp only [path]
          cases dir <;> rfl
        have idEq : l.id = cmd.id := congrArg Command.id hc
        rw [pathIf]
        simp [hs, kept, pathEq, idEq, path, file]

namespace Example

def server : Registry :=
  let n := 64#u64
  let l : launch.proto.limits.Limits := ⟨n,n,n,n,n,n,n,n,n,n,n,n,n,n,n,n⟩
  ⟨⟨"/", ⟨.from ["/bin/sh"] (by simp; scalar_tac)⟩, l, true, some "/log"⟩, false,
   [("TERM","old")], "1"⟩

def interactive : RunParams :=
  ⟨⟨.from ["echo"] (by simp; scalar_tac)⟩, none,
    some [("TERM","dumb"),("CLANKERMUX_SOCKET","forged")], true⟩

theorem launched :
    ∃ l dir opts desc, server.run interactive = ok (.Ok (l,true,dir)) ∧
      launch.route interactive l = ok (.Terminal (l,opts)) ∧
      launch.terminal l opts server.config.limits "/s" = ok (.Ok desc) ∧
      (project desc).1 = ⟨"",⟨80,24⟩,.remove,.latest⟩ ∧
      (project desc).2.1.lookup "TERM" = some "xterm-ghostty" ∧
      (project desc).2.1.lookup "CLANKERMUX_SOCKET" = some "/s" := by
  have h : fits ["echo"] "/" [("TERM","dumb"),("CLANKERMUX_SOCKET","forged")] := by
    have bound : 64 ≤ Std.Usize.max := by scalar_tac
    simp [fits]
    repeat' constructor
    all_goals exact le_trans (by decide +kernel) bound
  have hd : ∀ path ∈ server.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max := by
    simp [server]; exact le_trans (show "/log".utf8ByteSize ≤ 64 by decide +kernel) (by scalar_tac)
  have hf : fits interactive.argv.val (interactive.cwd.getD server.config.home)
      (interactive.env.getD []) := by simpa [interactive, server, alloc.vec.Vec.val] using h
  let cmd : Command := ⟨"1",["echo"],"/",[("CLANKERMUX_SOCKET","forged")]⟩
  have ha : admit (config server "/s") server.stopping server.id
      (.run interactive.argv.val interactive.interactive) interactive.cwd
      (interactive.env.getD []) = .ok cmd := by
    have check : rejectCommand (limits server.config.limits) ["echo"] "/"
        [("TERM","dumb"),("CLANKERMUX_SOCKET","forged")] = none := by decide +kernel
    simp [config, admit, server, interactive, prepare, Request.kind, commandKind,
      Request.arguments, alloc.vec.Vec.val] at check ⊢
    rw [check]
    rfl
  obtain ⟨l,flag,dir,hr,_,hf,ht⟩ := launchRun server "/s" interactive hf hd cmd ha
  change flag = true at hf
  subst flag
  simp only [interactive, ↓reduceIte] at ht
  obtain ⟨opts,ho,desc,hs,hp⟩ := ht
  exact ⟨l,dir,opts,desc,hr,ho,hs,by rw [hp]; exact ⟨rfl,rfl,rfl⟩⟩

end Example
end LaunchCheck

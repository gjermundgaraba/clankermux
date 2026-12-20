import V2.Lifecycle
import Life.Funs
import LogRefinement
open Aeneas Aeneas.Std Result lifecycle

namespace Life
open V2.Lifecycle

def terminal (s : Session) : V2.Lifecycle.Terminal :=
  ⟨match s.body with | .Live _ => true | .Parked _ => false,
    s.exited_at, match s.on_exit with | .Remove => .remove | .Keep => .keep, s.removed⟩

def status : V2.Status → proto.message.Status
  | .running => .Running
  | .restored => .Restored
  | .exited => .Exited

theorem classify (s : Session) :
    s.status = ok (status (terminal s).status) ∧ s.gone = ok (terminal s).gone ∧
    if (terminal s).running then
      ∃ l, s.body = .Live l ∧ s.running = ok (.Ok l)
    else ∃ e, s.running = ok (.Err (.NotRunning, e)) := by
  obtain ⟨policy, stamp, removed, body, _, _, _, _, _, _, _, _⟩ := s
  cases body <;> cases stamp <;> cases policy <;> cases removed <;>
    simp [terminal, status, Terminal.status, V2.Status.ofObservation, Terminal.gone, Terminal.running,
      Session.status, Session.gone, Session.running,
      proto.message.OnExit.Insts.CoreCmpPartialEqOnExit.eq, proto.message.OnExit.read_discriminant, core.option.Option.is_some,
      core.convert.IntoFrom.into, lifecycle.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from]

def exit : proto.message.Exit → V2.Exit
  | .Code code => .code code.val
  | .Signal sig => .signal sig

abbrev Notices := alloc.vec.Vec (Std.U64 × Std.U64)

def empty : Notices := ⟨.from [] (by simp)⟩

def terminated (s : Session) (v : Live) (e : proto.message.Exit) (stamp : String)
    (i : Std.U64) (notices : Notices) (t : entry.stream.Stream) : Snapshot × Session :=
  let flushed : Effects := ⟨notices, empty⟩
  let final := { v with pty := none, stream := t, term := ⟨⟨empty, empty⟩⟩ }
  let removed := some (t, proto.message.StatusReason.Exit)
  let snapshot : Snapshot := ⟨s.id, s.on_exit, t, removed, some e, some stamp, false⟩
  (snapshot, { s with
    exited_at := some stamp, body := .Live final, revision := i,
    exit := some e, flushed := some (v.stream, flushed, none), dropped := removed,
    sent := some snapshot, wake := ⟨some true⟩, park_due := ⟨some false⟩ })

private theorem copies (e : proto.message.Exit) :
    proto.message.Exit.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> simp [proto.message.Exit.Insts.CoreCloneClone.clone,
    alloc.string.String.Insts.CoreCloneClone.clone]

theorem endCall (s : Session) (v : Live) (e : proto.message.Exit) (stamp : String)
    (live : s.body = .Live v) (i : Std.U64) (inc : s.revision + 1#u64 = ok i)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max) :
    s.end e stamp = (do
      let stream ← entry.stream.Stream.add_marker v.stream (.Exited (copied e))
      ok (terminated s v e stamp i ⟨.from _ fits⟩ stream)) := by
  simp [Session.end, inc, copies, bind_ok, live, Session.live_mut, lifecycle.core.option.Option.expect,
    lifecycle.core.option.Option.unwrap, Terminal.handler_mut, core.mem.take,
    Aeneas.Std.alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new, alloc.vec.Vec.from,
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, -List.length_append, fits, Session.flush_effects,
    lifecycle.Stream.add_marker, Session.drop_transient_records, Session.to_proto, announced, Notify.notify_waiters,
    Notify.notify_one, terminated, empty]

theorem releaseHeld (s : Session) (v : Live) (e : proto.message.Exit) (stamp : String)
    (live : s.body = .Live v) (i : Std.U64) (inc : s.revision + 1#u64 = ok i)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (t : entry.stream.Stream) (marked : entry.stream.Stream.add_marker v.stream (.Exited (copied e)) = ok t) :
    ∃ snapshot next, ∃ observed : Effects, ∃ after : Live,
      s.end e stamp = ok (snapshot, next) ∧ next.body = .Live after ∧
      next.flushed = some (v.stream, observed, none) ∧
      observed.notices.val = v.term.effects.notices.val ++ v.term.effects.held.val ∧
      observed.held.val = [] ∧ after.term.effects.notices.val = [] ∧ after.term.effects.held.val = [] := by
  have call := endCall s v e stamp live i inc fits
  rw [marked, bind_ok] at call
  refine ⟨_, _, ⟨⟨.from _ fits⟩, empty⟩, { v with pty := none, stream := t, term := ⟨⟨empty, empty⟩⟩ },
    call, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [alloc.vec.Vec.val, empty]

theorem close (s : Session) (v : Live) (e : proto.message.Exit) (stamp : String)
    (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    {c l xs ms} (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1)) :
    let expected := V2.Lifecycle.close (terminal s) s.revision.val (StreamProof.history xs ms)
      stamp (exit e)
    ∃ snapshot next, ∃ after : Live, ∃ entries,
      s.end e stamp = ok (snapshot, next) ∧ next.body = .Live after ∧ after.pty = none ∧
      next.sent = some snapshot ∧ snapshot.id = s.id ∧ snapshot.on_exit = s.on_exit ∧
      snapshot.exit = next.exit ∧ snapshot.exited_at = some stamp ∧
      terminal next = expected.terminal ∧ next.exit.map exit = some expected.exit ∧
      next.revision.val = expected.revision ∧
      next.status = ok .Exited ∧ next.gone = ok expected.terminal.gone ∧
      Reachable c l xs entries after.stream ∧ StreamProof.history xs entries = expected.history ∧
      (Finality.Running ms → Finality.Legal xs entries ∧ ¬ Finality.Running entries) := by
  obtain ⟨i, inc, val⟩ := checkedSum s.revision (1#u64) revision rfl
  let k := entry.stream.MarkerKind.Exited (copied e)
  obtain ⟨t, mark⟩ := markerSuccess reach k total seq room
  let recd : Recorded := ⟨ms.length + 1, xs.length, k⟩
  have projection : StreamProof.exit (copied e) = exit e := by cases e <;> rfl
  have step := endCall s v e stamp live i inc fits
  rw [mark, bind_ok] at step
  let result := terminated s v e stamp i ⟨.from _ fits⟩ t
  refine ⟨result.1, result.2, { v with pty := none, stream := t, term := ⟨⟨empty, empty⟩⟩ },
    ms ++ [recd], step, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, val, ?_, ?_, reach.add mark, ?_, ?_⟩
  · simp [V2.Lifecycle.close, terminal, result, terminated, live]
  · exact (classify result.2).1
  · simpa [V2.Lifecycle.close, terminal, result, terminated, live] using (classify result.2).2.1
  · simp [V2.Lifecycle.close, StreamProof.history, V2.History.mark,
      recd, k, StreamProof.marker, StreamProof.kind, projection]
  · intro running
    constructor
    · intro m mem status eq
      rcases List.mem_append.mp mem with old | last
      · exact False.elim (running m old status eq)
      · obtain rfl := List.mem_singleton.mp last
        simp [recd]
    · intro h
      exact h recd (List.mem_append_right _ (by simp)) (copied e) rfl

def localExit : entry.proto.message.Exit → proto.message.Exit
  | .Code n => .Code n
  | .Signal sig => .Signal sig

def session (s : entry.stream.Stream) (done : Option (String × entry.proto.message.Exit)) : Session :=
  ⟨.Keep, done.map Prod.fst, false, .Live ⟨none, none, s, ⟨⟨empty, empty⟩⟩⟩, 0#u64,
    done.map fun pair => localExit pair.2, none, none, none, ⟨none⟩, ⟨none⟩, ""⟩

theorem guards (s : entry.stream.Stream) (e : entry.proto.message.Exit) (stamp : String) :
    let before := session s none
    let after := session s (some (stamp, e))
    before.status = ok .Running ∧ (∃ l, before.running = ok (.Ok l)) ∧
      after.status = ok .Exited ∧ (∃ msg, after.running = ok (.Err (.NotRunning, msg))) := by
  refine ⟨rfl, ⟨_, rfl⟩, rfl, ?_⟩
  simp [Session.running, session, core.convert.IntoFrom.into,
    lifecycle.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from]

def finish (s : entry.stream.Stream) (e : entry.proto.message.Exit) (stamp : String) :
    Result (entry.stream.Stream × String × entry.proto.message.Exit) := do
  let (_, result) ← (session s none).end (localExit e) stamp
  match result.body, result.exited_at, result.exit with
  | .Live v, some atTime, some actual => ok (v.stream, atTime, copied actual)
  | _, _, _ => fail .panic

theorem ended (s : entry.stream.Stream) (e : entry.proto.message.Exit) (stamp : String) :
    finish s e stamp = (do
      let t ← s.add_marker (.Exited e)
      ok (t, stamp, e)) := by
  let v : Live := ⟨none, none, s, ⟨⟨empty, empty⟩⟩⟩
  have inc : (session s none).revision + 1#u64 = ok (1#u64) := by rfl
  have fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max := by
    simp [v, empty, alloc.vec.Vec.val]
  have eq : copied (localExit e) = e := by cases e <;> rfl
  rw [finish, endCall _ v _ _ rfl _ inc fits]
  cases call : s.add_marker (.Exited e) <;> simp [v, eq, call, terminated]

def completion (c : Completion) : V2.Log.Completion :=
  ⟨exit c.exit, c.offset.val, c.incomplete, c.unsaved⟩

def slot : Option runner.Entry → Slot
  | none => vacant
  | some (.Standalone screen) => ⟨some screen.val, none⟩
  | some (.Command screen stop w) =>
    ⟨screen.map UScalar.val, some ⟨stop.key.val, stop.cancelled, w.token.val, w.at.map completion⟩⟩

theorem visible (s : State) (id : Str) :
    ∃ screen, s.terminal id = ok screen ∧ screen.map UScalar.val = (slot (s.sessions id)).screen := by
  cases h : s.sessions id with
  | none => simp [State.terminal, lifecycle.alloc.collections.btree.map.BTreeMap.get, Key.key,
      core.option.Option.and_then, h, slot, vacant]
  | some e =>
    cases e <;> simp [State.terminal, lifecycle.alloc.collections.btree.map.BTreeMap.get, Key.key,
      core.option.Option.and_then, h, slot, runner.Entry.terminal,
      State.terminal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EntryOptionU64.call_once,
      core.option.OptionShared0T.cloned, core.clone.impls.CloneU64.clone, core.option.Option.as_ref]
    split <;> simp_all

theorem receiver (s : State) (p : proto.message.FollowParams)
    (fits : p.session.toByteArray.size ≤ Std.U32.max) :
    ∃ watch, live s p = ok watch ∧
      watch.map (fun w => (w.token.val, w.at.map completion)) =
        channel (slot (s.sessions (toStr p.session fits))) := by
  have room : p.session.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  simp [live, lifecycle.alloc.collections.btree.map.BTreeMap.get, Key.key,
    alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, alloc.string.String.as_str, room]
  cases s.sessions (toStr p.session fits) with
  | none => simp [slot, vacant, channel]
  | some e => cases e <;> simp [slot, channel, watch.Receiver.clone]

abbrev Observed := watch.Receiver (Option Completion) × Option (core.time.Duration × Bool)

def poll (seen : Observed) : V2.Lifecycle.Poll :=
  ⟨seen.1.token.val, seen.1.at.map completion, seen.2⟩

theorem observe (s : State) (p : proto.message.FollowParams) (value : Option Completion)
    (fits : p.session.toByteArray.size ≤ Std.U32.max) :
    ∃ result, lifecycle.observe s p value = ok result ∧
      result.map poll = V2.Lifecycle.observe (slot (s.sessions (toStr p.session fits)))
        (p.timeout_ms.map UScalar.val) (value.map completion) := by
  obtain ⟨r, read, same⟩ := receiver s p fits
  simp only [V2.Lifecycle.observe, ← same]
  cases r with
  | none => simp [lifecycle.observe, read]
  | some w =>
    cases t : p.timeout_ms with
    | none => simp [lifecycle.observe, read, t, core.option.Option.filter, poll]
    | some n =>
      simp [lifecycle.observe, read, t, core.option.Option.filter, poll,
        lifecycle.observe.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once,
        core.time.Duration.from_millis, core.option.Option.is_some]
      split_ifs <;> cases k : n.val <;> simp_all [Nat.mul_comm]

def params (p : proto.message.FollowParams) : logcheck.proto.message.FollowParams :=
  ⟨p.session, p.after, p.timeout_ms, p.max_bytes⟩

theorem query (s : State) (p : proto.message.FollowParams)
    (m : Option logcheck.log.Marker)
    (value : Option Completion) (sample : V2.Lifecycle.Poll → logcheck.follow.Done)
    (path : logcheck.std.path.Path) (frame : Std.U64) (fits : p.session.toByteArray.size ≤ Std.U32.max) :
    ∃ request, lifecycle.observe s p value = ok request ∧
      request.map poll = V2.Lifecycle.observe (slot (s.sessions (toStr p.session fits)))
        (p.timeout_ms.map UScalar.val) (value.map completion) ∧
      Follow.agrees
        (logcheck.follow.Registry.follow (Follow.registry p.session m path frame) (params p)
          (request.map (sample ∘ poll)))
        (V2.Lifecycle.query (m.map fun x => Follow.marker (some x))
          (slot (s.sessions (toStr p.session fits)))
          (value.map completion) (Follow.watch ∘ sample) (Follow.file path)
          p.after.val (p.max_bytes.map UScalar.val) (p.timeout_ms.map UScalar.val)) := by
  obtain ⟨request, read, seen⟩ := observe s p value fits
  refine ⟨request, read, seen, ?_⟩
  rw [V2.Lifecycle.query, ← seen]
  simpa only [params, Option.map_map, Function.comp_def] using
    Follow.checked (params p) m (request.map (sample ∘ poll)) path frame fits

open lifecycle.alloc.collections.btree.map.BTreeMap

private theorem updated {V : Type} (m : Str → Option V) (id : Str) (v : Option V) :
    replaceAt m id v id = v := by simp [replaceAt]

private theorem other {V : Type} (m : Str → Option V) (id : Str) (v : Option V)
    (k : Str) (h : k ≠ id) : replaceAt m id v k = m k := by simp [replaceAt, h]

def unchanged (s next : State) (id : Str) : Prop :=
  ∀ k, k ≠ id → next.sessions k = s.sessions k

def lookup (s : State) (id : Str) (r : Except V2.ErrorCode Nat) : Prop :=
  match r with
  | .ok n => ∃ h, s.get id = ok (.Ok h) ∧ h.val = n
  | .error e => e = .noSuchSession ∧ ∃ msg, s.get id = ok (.Err (.NoSuchSession, msg))

theorem get (s : State) (id : Str) : lookup s id (V2.Lifecycle.get (slot (s.sessions id))) := by
  obtain ⟨o, call, visible⟩ := visible s id
  cases o <;> simp [lookup, V2.Lifecycle.get, ← visible, State.get,
    call, core.option.Option.ok_or_else,
    State.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once, alloc.string.String.new]

theorem retain (file : tempfile.NamedTempFile) : keep_log file = ok ⟨file.key, true⟩ := by
  simp [keep_log, tempfile.NamedTempFile.disable_cleanup, tempfile.NamedTempFile.into_file]

theorem registerScreen (s : State) (id : String) (screen : Std.U64)
    (fits : id.toByteArray.size ≤ Std.U32.max) :
    let key := toStr id fits
    ∃ next, register s ⟨id⟩ screen = ok next ∧ unchanged s next key ∧
      slot (next.sessions key) = standalone screen.val ∧ lookup next key (.ok screen.val) := by
  intro key
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  let m := replaceAt s.sessions key (some (runner.Entry.Standalone screen))
  refine ⟨⟨m⟩, ?_, other _ _ _, ?_, ?_⟩
  · simp [register, alloc.string.String.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
      lift, lifecycle.alloc.collections.btree.map.BTreeMap.insert, Key.key,
      alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, alloc.string.String.as_str, room, m, key]
  · simp [m, updated, slot, standalone]
  · simpa [m, updated, slot, V2.Lifecycle.get] using get ⟨m⟩ key

theorem registerCommand (s : State) (id : String) (screen : Option Std.U64)
    (stop : CancellationToken) (watch : Std.U64) (fits : id.toByteArray.size ≤ Std.U32.max) :
    let key := toStr id fits
    let registered := command (screen.map UScalar.val) stop.key.val stop.cancelled watch.val
    ∃ next, register_command s id screen stop ⟨none, watch⟩ = ok next ∧ unchanged s next key ∧
      slot (next.sessions key) = registered ∧ lookup next key (V2.Lifecycle.get registered) := by
  intro key registered
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  let m := replaceAt s.sessions key (some (runner.Entry.Command screen stop ⟨none, watch⟩))
  refine ⟨⟨m⟩, ?_, other _ _ _, ?_, ?_⟩
  · cases screen <;> simp [register_command, alloc.string.String.Insts.CoreCloneClone.clone,
      core.option.Option.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
      CancellationToken.clone, lifecycle.alloc.collections.btree.map.BTreeMap.insert, Key.key,
      alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, alloc.string.String.as_str,
      room, m, key]
  · simp [m, updated, slot, registered, command]
  · simpa [m, updated, slot, registered, command] using get ⟨m⟩ key

theorem cancel (s : State) (id : Str) :
    ∃ r next, stop_command s id = ok (r, next) ∧ unchanged s next id ∧
      (match r with
        | .Ok _ => Except.ok ()
        | .Err (.NoSuchSession, _) => .error V2.ErrorCode.noSuchSession
        | .Err _ => .error .internal, slot (next.sessions id)) =
      stop (slot (s.sessions id)) := by
  simp [stop_command, get_mut]
  cases h : s.sessions id with
  | none =>
    simp [lifecycle.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from, stop,
      slot, vacant, unchanged, updated]
    exact other _ _ _
  | some e =>
    cases e with
    | Standalone =>
      simp [lifecycle.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from, stop,
        slot, unchanged, updated]
      exact other _ _ _
    | Command screen token w =>
      obtain ⟨done, key⟩ := w
      cases done <;> simp [watch.Receiver.borrow, CancellationToken.cancel,
        slot, stop, unchanged, updated] <;> exact other _ _ _

local macro "retireSimp" : tactic => `(tactic|
  simp [slot, V2.Lifecycle.retire, Option.filter, completion, vacant,
    watch.Receiver.borrow, core.option.Option.as_ref,
    core.option.Option.is_some_and, core.option.Option.take, lifecycle.retire.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompletionBool.call_once,
    runner.Entry.terminal, core.option.OptionShared0T.cloned, core.clone.impls.CloneU64.clone,
    lifecycle.alloc.collections.btree.map.BTreeMap.remove, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    updated, unchanged, *] <;> (intro k distinct; simp [replaceAt, distinct]))

theorem withdraw (s : State) (id : Str) :
    ∃ screen next, lifecycle.retire s id = ok (screen, next) ∧ unchanged s next id ∧
      (screen.map UScalar.val, slot (next.sessions id)) = V2.Lifecycle.retire (slot (s.sessions id)) := by
  simp [lifecycle.retire, get_mut]
  cases h : s.sessions id with
  | none => retireSimp
  | some e =>
    cases e with
    | Standalone t => retireSimp
    | Command screen token w =>
      obtain ⟨done, key⟩ := w
      cases done with
      | none => cases screen <;> retireSimp
      | some c => cases screen <;> cases u : c.unsaved <;> retireSimp

def removed : Removal → RemovePlan
  | .Mark screen b => .mark screen.val b
  | .Close screen .Removed => .close screen.val true
  | .Close screen _ => .close screen.val false
  | .Wake screen => .wake screen.val
  | .Erase id => .erase id
  | .SessionRemoved id => .removed id

theorem removeNow (s : State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max) :
    let key := toStr id fits
    ∃ next effects, remove_now s id [] = ok (next, effects) ∧ unchanged s next key ∧
      (slot (next.sessions key), effects.map removed) = removePlan id (slot (s.sessions key)) := by
  intro key
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  obtain ⟨screen, next, call, otherKeys, result⟩ := withdraw s key
  refine ⟨next, ?_⟩
  rw [removePlan, ← result]
  unfold key at call
  cases screen <;> simp [remove_now, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
    alloc.string.String.as_str, room, call, Trace.emit, alloc.string.String.Insts.CoreCloneClone.clone,
    otherKeys, removed]

def action : Event → Option EndPlan
  | .Drained batch => some (.pending batch.val)
  | .SessionExited snapshot => snapshot.exit.map fun e => .exited snapshot.id (exit e)
  | .Erase id => some (.erase id)
  | .Defer id => some (.defer id)
  | .Save screen => some (.save screen.val)

theorem dispatch (s : Session) (screen : Std.U64) (e : proto.message.Exit) (stamp : String)
    (drained : Std.U64) (stopping : Bool)
    {v c l xs ms} (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1)) :
    ∃ snap next actions, s.end e stamp = ok (snap, next) ∧
      lifecycle.ended s screen e stamp drained stopping [] = ok (next, actions) ∧
      actions.map action =
        (endPlan screen.val drained.val s.id (terminal s).onExit stopping (exit e)).map some := by
  obtain ⟨snap, next, _, _, call, _, _, _, id, policy, same, _, _, result, _⟩ :=
    close s v e stamp live fits revision reach total seq room
  have observed : snap.exit.map exit = some (exit e) := by rw [same]; exact result
  obtain ⟨orig, value, sameExit⟩ := Option.map_eq_some_iff.mp observed
  refine ⟨snap, next, ?_⟩
  cases h : s.on_exit <;> cases stopping <;>
    simp [lifecycle.ended, call, Trace.emit, alloc.string.String.Insts.CoreCloneClone.clone,
      proto.message.OnExit.Insts.CoreCmpPartialEqOnExit.eq, proto.message.OnExit.read_discriminant,
      policy, id, h, action, endPlan, terminal, value, sameExit]

theorem afterRemoval (s : State) (p : proto.message.FollowParams)
    (fits : p.session.toByteArray.size ≤ Std.U32.max)
    (m : Option logcheck.log.Marker)
    (value : Option Completion) (sample : V2.Lifecycle.Poll → logcheck.follow.Done)
    (path : logcheck.std.path.Path) (frame : Std.U64) :
    let key := toStr p.session fits
    let remaining := (removePlan p.session (slot (s.sessions key))).1
    ∃ next effects request,
      remove_now s p.session [] = ok (next, effects) ∧
      lookup next key (.error .noSuchSession) ∧
      lifecycle.observe next p value = ok request ∧
      request.map poll = V2.Lifecycle.observe remaining
        (p.timeout_ms.map UScalar.val) (value.map completion) ∧
      Follow.agrees
        (logcheck.follow.Registry.follow (Follow.registry p.session m path frame) (params p)
          (request.map (sample ∘ poll)))
        (V2.Lifecycle.query (m.map fun x => Follow.marker (some x)) remaining
          (value.map completion) (Follow.watch ∘ sample) (Follow.file path)
          p.after.val (p.max_bytes.map UScalar.val) (p.timeout_ms.map UScalar.val)) := by
  intro key remaining
  obtain ⟨next, effects, removed, _, result⟩ := removeNow s p.session fits
  have same : slot (next.sessions key) = remaining := congrArg Prod.fst result
  obtain ⟨request, read, seen, reply⟩ := query next p m value sample path frame fits
  refine ⟨next, effects, request, removed, ?_, read, ?_⟩
  · have gone := get next key
    rw [same] at gone
    exact gone
  · rw [← same]
    exact ⟨seen, reply⟩

end Life

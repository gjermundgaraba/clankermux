import V2.Shutdown
import Life
import Launch
import Shutdown.Funs
open Aeneas Aeneas.Std Result shutdown V2.Shutdown

namespace ShutdownCheck

def server (stopping commands : Bool) : Registry :=
  ⟨⟨.Launches,stopping⟩,⟨.Commands,commands⟩,⟨.Attachments,false⟩,
    ⟨.Server,false⟩,⟨.Connections,false⟩,.Lock⟩

def read : Call → Option Op
  | .Close .Launches => some (.close .launches)
  | .Close .Attachments => some (.close .attachments)
  | .Close .Connections => some (.close .connections)
  | .Cancel .Commands => some .cancelCommands
  | .Cancel .Server => some .cancelServer
  | .Wait .Launches => some .drainLaunches
  | .Timeout n .Commands => some (.awaitCommands n)
  | .Timeout n .Attachments => some (.drain .attachments n)
  | .Timeout n .Connections => some (.drain .connections n)
  | .Spawn => some .spawnParks
  | .Join => some .joinParks
  | .CloseAll => some .closeTerminals
  | .Flock .Lock .Unlock => some .unlock
  | _ => none

theorem schedule (stopping commands : Bool) :
    ∃ calls, (server stopping commands).stop [] = ok calls ∧ calls.mapM read = some order := by
  have sum : core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add 5000000000 2000000000 =
      ok 7000000000 := by simp [core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add, U64.max_eq]
  simp [server, Registry.stop, Registry.wait_for_commands, STOP_AFTER, STOP_GRACE, core.time.Duration.from_secs,
    Tracker.close, Token.cancel, Tracker.wait, Registry.sessions, Snapshot.spawn, Snapshot.close_all,
    JoinSet.join_next, timeout, flock, alloc.collections.linked_list.LinkedList.push_back, sum]
  rfl

theorem admission (cfg : V2.Launch.Config) (r : V2.Launch.Request) (id : String)
    (cwd : Option String) (env : V2.Launch.Env) (commands : Bool) :
    (do
      let closing ← (server true commands).is_stopping
      ok (V2.Launch.admit cfg closing id r cwd env)) =
      ok (.error (if r.kind.managed && !cfg.logging then .invalidRequest else .internal)) := by
  simp [server, Registry.is_stopping, Tracker.is_closed, admissionClosed]

theorem refused (r : launch.Registry) (socket : String) (p : launch.proto.message.CreateParams)
    (h : LaunchCheck.fits (p.argv.getD r.config.shell).val (p.cwd.getD r.config.home) (p.env.getD [])) :
    LaunchCheck.reports (fun x => (LaunchCheck.command x.1, LaunchCheck.options x.2))
      (do let b ← (server true true).is_stopping; launch.Registry.create {r with stopping := b} p)
      (.error .internal) := by
  have step := LaunchCheck.create {r with stopping := true} socket p h
  rw [admissionClosed] at step
  simpa [server, Registry.is_stopping, Tracker.is_closed, V2.Launch.Request.kind,
    V2.Launch.Kind.managed, Except.map] using step

theorem refusedRun (r : launch.Registry) (socket : String) (p : launch.proto.message.RunParams)
    (h : LaunchCheck.fits p.argv.val (p.cwd.getD r.config.home) (p.env.getD []))
    (hd : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max) :
    LaunchCheck.reports (fun x => (LaunchCheck.command x.1, V2.Launch.commandKind x.2.1, x.2.2.val))
      (do let b ← (server true true).is_stopping; launch.Registry.run {r with stopping := b} p)
      (.error (if r.config.log_dir = none then .invalidRequest else .internal)) := by
  have step := LaunchCheck.run {r with stopping := true} socket p h hd
  rw [admissionClosed] at step
  have managed : (V2.Launch.commandKind p.interactive).managed = true := by
    cases p.interactive <;> rfl
  simpa [server, Registry.is_stopping, Tracker.is_closed, V2.Launch.Request.kind,
    LaunchCheck.config, managed, Except.map] using step

theorem runWithoutLog (r : launch.Registry) (p : launch.proto.message.RunParams)
    (disabled : r.config.log_dir = none) :
    ∃ msg, (do let b ← (server true true).is_stopping
               launch.Registry.run {r with stopping := b} p) = ok (.Err (.InvalidRequest, msg)) := by
  simp [server, Registry.is_stopping, Tracker.is_closed, launch.Registry.run, disabled,
    launch.core.option.Option.as_deref, core.option.Option.ok_or_else,
    launch.Registry.run.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
    core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    Rendezvous.bytesRoundtrip, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem routine (closing changed dirty : Bool) :
    (server closing false).routine changed dirty = ok (routineSave closing changed dirty) := by
  cases closing <;> cases changed <;> cases dirty <;>
    simp [server, Registry.routine, Registry.is_stopping, Tracker.is_closed, routineSave]

abbrev Lookup := String → Option Std.U64

def get : core.ops.function.FnOnce Lookup String (core.result.Result Std.U64 Unit) where
  call_once lookup id := ok (match lookup id with
    | some current => .Ok current
    | none => .Err ())

theorem parkIf (closing commands changed dirty marked : Bool) (id : String) (held : Std.U64)
    (lookup : Lookup) :
    Registry.park_if get (server closing commands) changed dirty marked id held lookup =
      ok (parkTarget (routineSave closing changed dirty) marked held (lookup id)) := by
  cases closing <;> cases changed <;> cases dirty <;> cases marked <;>
    simp [Registry.park_if, server, Registry.is_stopping, Tracker.is_closed, get, parkTarget, stale,
      routineSave, Registry.park_if.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      alloc.string.String.Insts.CoreCloneClone.clone] <;>
    cases lookup id <;>
    simp [apply_ite ok, core.result.Result.is_ok_and, Arc.ptr_eq,
      Registry.park_if.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]

theorem cancelled (closing commands : Bool) :
    (server closing commands).child = ok (requestingStop commands false) := by
  cases commands <;> simp [server, Registry.child, Token.child_token, requestingStop]

def erased : lifecycle.runner.Entry → runner.Entry
  | .Standalone s => .Standalone s
  | .Command s _ w => .Command s () ⟨w.token,w.at.map fun _ => ()⟩

def slot (e : lifecycle.runner.Entry) := Life.slot (some e)

abbrev Watch := Nat × Option lifecycle.Completion

def channel (w : Watch) := (w.1, w.2.map Life.completion)

def select (e : lifecycle.runner.Entry) : Result (Option Watch × Option Nat) := do
  let k ← watch_key (erased e)
  let s ← screen_key (erased e)
  let initial := match e with
    | .Standalone _ => none
    | .Command _ _ w => w.at
  ok (k.map (fun id => (id.val, initial)), s.map UScalar.val)

theorem project (e : lifecycle.runner.Entry) :
    ∃ watch, select e = ok (watch, (slot e).screen) ∧
      watch.map channel = V2.Lifecycle.channel (slot e) := by
  cases e <;> simp [select, channel, slot, Life.slot, erased, watch_key, screen_key, watch.Receiver.clone,
    runner.Entry.terminal, core.option.Option.as_ref, core.option.OptionShared0T.cloned,
    core.clone.impls.CloneU64.clone, V2.Lifecycle.channel]
  split <;> simp_all

def collect : List lifecycle.runner.Entry → Result (List Watch × List Nat)
  | [] => ok ([],[])
  | e :: rest => do
    let (key,screen) ← select e
    let (keys,screens) ← collect rest
    ok (key.toList ++ keys,screen.toList ++ screens)

theorem snapshot (entries : List lifecycle.runner.Entry) :
    let slots := entries.map slot
    ∃ ws, collect entries = ok (ws, terminals slots) ∧ ws.map channel = watchers slots := by
  induction entries with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨watch, selected, h⟩ := project e
    obtain ⟨ws, okRest, channels⟩ := ih
    refine ⟨watch.toList ++ ws, ?_, ?_⟩
    · simp only [collect, selected, okRest, terminals, bind_ok, List.map_cons, List.filterMap_cons]
      cases (slot e).screen <;> simp
    · simp only [List.map_append, channels, watchers, List.map_cons, List.filterMap_cons, ← h]
      cases watch <;> simp

theorem draining (next : Option (core.result.Result Unit Unit)) :
    again next = ok next.isSome := by cases next <;> rfl

theorem present (observed : Option lifecycle.Completion) :
    shutdown.matches (observed.map fun _ => ()) = ok (observed.map Life.completion).isSome := by
  cases observed <;> rfl

inductive Observation where
  | arrived (value : lifecycle.Completion)
  | closed
  | waiting

def Observation.poll (elapsed budget : Nat) : Observation → Poll
  | .arrived _ => .returned
  | .closed => .closed
  | .waiting => if elapsed < budget then .pending else .expired

def wait (observe : Nat → Observation) (elapsed budget : Nat) (rest : List Op) :
    List Watch → Result (ResultWait × List Op)
  | [] => ok (⟨[], [], false⟩, rest)
  | (k, initial) :: ws => do
    let observed := observe k
    let value := initial <|> match observed with
      | .arrived v => some v
      | _ => none
    let ready ← shutdown.matches (value.map fun _ => ())
    if ready || (match observed with | .closed => true | _ => false) then
      let (r, next) ← wait observe elapsed budget rest ws
      ok ({r with settled := (k, ready) :: r.settled}, next)
    else
      let pending := k :: ws.map Prod.fst
      if elapsed < budget then ok (⟨[], pending, false⟩, [])
      else ok (⟨[], pending, true⟩, rest)

theorem waiting (observe : Nat → Observation) (elapsed budget : Nat) (rest : List Op) (ws : List Watch) :
    let r := results (fun k => (observe k).poll elapsed budget) (ws.map channel)
    wait observe elapsed budget rest ws = ok (r, if r.finished then rest else []) := by
  induction ws with
  | nil => simp [wait, results, ResultWait.finished]
  | cons w ws ih =>
    obtain ⟨k, initial⟩ := w
    simp only [wait, List.map_cons, present]
    cases initial <;> cases h : observe k <;>
      simp [channel, results, h, Observation.poll, ih, ResultWait.finished]
    split <;> simp_all [ResultWait.finished, channel, Function.comp_def]

abbrev Join := Option (core.result.Result Unit Unit)

def joinLoop (rest : List Op) : List Join → Result (List Op)
  | [] => ok []
  | j :: js => do
    let more ← again j
    if more then joinLoop rest js else ok rest

theorem joinUntilEmpty (rest : List Op) (joins : List Join) :
    joinLoop rest joins = ok (if joins.any Option.isNone then rest else []) := by
  induction joins with
  | nil => rfl
  | cons j js ih =>
    cases j <;> simp [joinLoop, draining, ih]
    rfl

def afterLaunches (entries : List lifecycle.runner.Entry) (observe : Nat → Observation)
    (elapsed : Nat) (joins : List Join) : Result (ResultWait × List Op) := do
  let calls ← (server false false).stop []
  match calls.mapM read with
  | some (.close .launches :: .cancelCommands :: .drainLaunches :: .awaitCommands ns :: rest) =>
    let selected ← collect entries
    let (r, next) ← wait observe elapsed ns rest selected.1
    match next with
    | [] => ok (r, [])
    | .spawnParks :: .joinParks :: tail =>
      let suffix ← joinLoop (tail.take 1) joins
      ok (r, .spawnParks :: .joinParks :: suffix)
    | _ => fail .panic
  | _ => fail .panic

theorem registeredWatch (next : lifecycle.State) (key : Str)
    (screen : Option Nat) (token : Nat) (cancelled : Bool) (watch : Nat)
    (inserted : Life.slot (next.sessions key) = V2.Lifecycle.command screen token cancelled watch)
    (entries prior later : List lifecycle.runner.Entry)
    (included : entries = prior ++ (next.sessions key).toList ++ later)
    (observe : Nat → Observation) (elapsed : Nat) (joins : List Join)
    (ready : Settled (fun k => (observe k).poll elapsed 7000000000) (watchers (prior.map slot)))
    (pending : observe watch = .waiting) :
    let poll := fun k => (observe k).poll elapsed 7000000000
    let settled := (watchers (prior.map slot)).map (receipt poll)
    let skipped := watch :: (watchers (later.map slot)).map Prod.fst
    afterLaunches entries observe elapsed joins =
      ok (⟨settled, skipped, decide (7000000000 ≤ elapsed)⟩,
        if elapsed < 7000000000 then []
        else if joins.any Option.isNone then [.spawnParks, .joinParks, .closeTerminals]
        else [.spawnParks, .joinParks]) := by
  obtain ⟨calls, stopped, plan⟩ := schedule false false
  obtain ⟨ws, selected, channels⟩ := snapshot entries
  have watches : ws.map channel =
      watchers (prior.map slot) ++ (watch, none) :: watchers (later.map slot) := by
    rw [channels, included]
    cases h : next.sessions key with
    | none => simp [h, Life.slot, V2.Lifecycle.vacant, V2.Lifecycle.command] at inserted
    | some e =>
      rw [h] at inserted
      change slot e = _ at inserted
      simp [watchers, inserted, V2.Lifecycle.command, V2.Lifecycle.channel]
  have stop : (observe watch).poll elapsed 7000000000 = .pending ∨
      (observe watch).poll elapsed 7000000000 = .expired := by
    simp [pending, Observation.poll]
    omega
  have result := sharedDeadline _ _ _ (watchers (later.map slot)) ready stop
  simp only [afterLaunches, stopped, bind_ok, plan, order, selected, waiting, watches, result]
  by_cases early : elapsed < 7000000000
  · simp [pending, Observation.poll, early, Nat.not_le.mpr early, ResultWait.finished]
  · simp [pending, Observation.poll, early, Nat.le_of_not_lt early, ResultWait.finished, joinUntilEmpty]
    split <;> rfl

theorem registeredExample (s : lifecycle.State) :
    let id := "00000000-0000-4000-8000-000000000007"
    let before : lifecycle.runner.Entry := .Command none ⟨true, 1#u64⟩ ⟨none, 6#u64⟩
    let after : lifecycle.runner.Entry := .Command none ⟨true, 3#u64⟩ ⟨none, 8#u64⟩
    let observe := fun k => if k = 7 then Observation.waiting else .closed
    ∃ next, lifecycle.register_command s id (some 4#u64) ⟨true, 2#u64⟩ ⟨none, 7#u64⟩ = ok next ∧
      let entries := [before] ++ (next.sessions (toStr id)).toList ++ [after]
      afterLaunches entries observe 6999999999 [] = ok (⟨[(6,false)], [7,8], false⟩, []) ∧
      afterLaunches entries observe 7000000000 [some (.Err ())] =
        ok (⟨[(6,false)], [7,8], true⟩, [.spawnParks, .joinParks]) ∧
      afterLaunches entries observe 7000000000 [some (.Err ()), none] =
        ok (⟨[(6,false)], [7,8], true⟩, [.spawnParks, .joinParks, .closeTerminals]) := by
  intro id before after observe
  obtain ⟨next, put, _, inserted, _⟩ :=
    Life.registerCommand s id (some 4#u64) ⟨true, 2#u64⟩ 7#u64 (by simp [U32.max_eq]; decide +kernel)
  refine ⟨next, put, ?_⟩
  have ready (n : Nat) : Settled (fun k => (observe k).poll n 7000000000)
      (watchers ([before].map slot)) := by
    change ∀ k, (k, none) ∈ [(6, none)] → _
    intro k hk
    simp at hk
    subst k
    exact Or.inr rfl
  have check (n : Nat) (js : List Join) :=
    registeredWatch next (toStr id) (some 4) 2 true 7 inserted _ [before] [after]
      rfl observe n js (ready n) rfl
  exact ⟨check _ _, check _ _, check _ _⟩

theorem save (s : Session) :
    (do let a ← worker s; ok (match a with | .Remove => Save.remove | .Park => .parkLocked)) =
      ok (finalSave (Life.terminal s.session)) := by
  have h := (Life.classify s.session).2.1
  simp [worker, Session.gone, h, finalSave]
  split <;> simp

theorem notices (s : Session) :
    ending s = ok (.Stopping, if (Life.terminal s.session).running then
      some (s.pgid,s.slave,.HUP) else none) := by
  have h := (Life.classify s.session).2.2
  split at h
  · rename_i t
    obtain ⟨_,_,live⟩ := h
    simp [ending, Session.close_attachments, Session.running, live, t]
  · rename_i t
    obtain ⟨_,dead⟩ := h
    simp [ending, Session.close_attachments, Session.running, dead, t]

def encode (call : shutdown.proto.message.ClosedReason × Option (Std.U64 × Std.U64 × Signal)) :
    Option (List Notice) :=
  match call with
  | (.Stopping, none) => some [.stopping]
  | (.Stopping, some (_,_,.HUP)) => some [.stopping,.hup]
  | _ => none

theorem closing (s : Session) :
    (do let calls ← ending s; ok (encode calls)) = ok (some (closeCalls (Life.terminal s.session))) := by
  simp [notices, closeCalls]
  split <;> rfl

end ShutdownCheck

import V2.Parking
import Parking.Funs
import ActivationProof
import Shutdown

open Aeneas Aeneas.Std Result parking tokio.time.instant
namespace Parking
open V2 hiding Session

def timing (p : V2.Parking.Timing) : ParkTiming :=
  ⟨p.interval, p.quiet, p.gap, p.busy⟩

def instant (limit tick : Nat) : Instant := ⟨limit, tick⟩

def changes (limit : Nat) (c : V2.Parking.Changes) : Unparked :=
  ⟨instant limit c.first, instant limit c.latest⟩

def schedule (limit : Nat) (s : V2.Parking.Schedule) : Session :=
  ⟨s.pending.map (changes limit), s.started.map (instant limit)⟩

def running : proto.message.Status → Bool
  | .Running => true
  | _ => false

theorem defaults :
    ParkTiming.Insts.CoreDefaultDefault.default = ok (timing V2.Parking.defaults) := by
  simp [ParkTiming.Insts.CoreDefaultDefault.default, core.time.Duration.from_secs]
  rfl

theorem initial (limit t : Nat) :
    Session.blank = ok (schedule limit V2.Parking.clean) ∧
    Session.created (instant limit t) =
      ok (schedule limit (V2.Parking.touch V2.Parking.clean t)) ∧
    parking.initial = ok ⟨0#u64⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  simp [Session.created, Unparked.at, Session.blank]
  rfl

theorem touch (limit now : Nat) (s : V2.Parking.Schedule) :
    (schedule limit s).touch (instant limit now) =
      ok (s.pending.isNone, schedule limit (V2.Parking.touch s now)) := by
  rcases s with ⟨_ | c, _⟩ <;>
    simp [schedule, Session.touch, Unparked.at, V2.Parking.touch, changes, instant]

open Instant.Insts

private theorem earlier (limit x y : Nat) :
    core.cmp.Ord.min.trait_default CoreCmpOrd (instant limit x) (instant limit y) =
      ok (instant limit (min y x)) := by
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.PartialOrd.lt_body, CoreCmpPartialOrdInstant.partial_cmp, instant, min_def, compare_lt_iff_lt]
  split <;> split <;> first | rfl | congr 2; omega

private theorem later (limit x y : Nat) :
    core.cmp.Ord.max.trait_default CoreCmpOrd (instant limit x) (instant limit y) =
      ok (instant limit (max y x)) := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.PartialOrd.lt_body, CoreCmpPartialOrdInstant.partial_cmp, instant, max_def, compare_lt_iff_lt]
  split <;> split <;> first | rfl | congr 2; omega

private theorem reached (limit x y : Nat) :
    core.cmp.PartialOrd.ge.trait_default CoreCmpPartialOrdInstant
      (instant limit x) (instant limit y) = ok (decide (y ≤ x)) := by
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, CoreCmpPartialOrdInstant.partial_cmp, instant, compare_gt_iff_gt]
  rw [Bool.eq_iff_iff]
  simp
  omega

def Fits (limit : Nat) (p : V2.Parking.Timing) (c : V2.Parking.Changes)
    (started : Option Nat) :=
  c.latest + p.quiet ≤ limit ∧ c.first + p.busy ≤ limit ∧
    ∀ t ∈ started, t + p.gap ≤ limit

theorem due (limit : Nat) (p : V2.Parking.Timing) (c : V2.Parking.Changes)
    (started : Option Nat) (room : Fits limit p c started) :
    (timing p).next_due (changes limit c) (started.map (instant limit)) =
      ok (instant limit (V2.Parking.due p c started)) := by
  have add (x y : Nat) (h : x + y ≤ limit) :
      CoreOpsArithAddDurationInstant.add (instant limit x) y = ok (instant limit (x + y)) := by
    simp [instant, CoreOpsArithAddDurationInstant.add, h]
  obtain ⟨hq, hb, hg⟩ := room
  simp [ParkTiming.next_due, changes, timing, add _ _ hq, add _ _ hb, earlier]
  cases started with
  | none => rfl
  | some t =>
    simp [parking.core.option.Option.map_or,
      ParkTiming.next_due.closure.Insts.CoreOpsFunctionFnOnceTupleInstantInstant.call_once,
      add _ _ (hg t rfl), later, V2.Parking.due]

def decision (limit : Nat) : V2.Parking.Poll → Poll
  | .stop => .Stop
  | .wait => .Wait
  | .request => .Request true
  | .sleep d => .Sleep (instant limit d)

theorem poll (limit now : Nat) (status : proto.message.Status)
    (p : V2.Parking.Timing) (s : V2.Parking.Schedule)
    (room : ∀ c ∈ s.pending, Fits limit p c s.started) :
    parking.poll (schedule limit s) status (timing p) (instant limit now) =
      ok (decision limit (V2.Parking.poll p (running status) s now)) := by
  have ne : core.cmp.PartialEq.ne.trait_default
      proto.message.Status.Insts.CoreCmpPartialEqStatus status .Running = ok (!running status) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      proto.message.Status.Insts.CoreCmpPartialEqStatus.eq]
    cases status <;> simp [proto.message.Status.read_discriminant, running]
  rcases s with ⟨_ | c, started⟩
  · cases h : running status <;> simp [parking.poll, ne, h, schedule, V2.Parking.poll, decision]
  have d := due limit p c started (room c rfl)
  cases h : running status <;> simp [parking.poll, ne, h, schedule, V2.Parking.poll, d, reached]
  · rfl
  · split <;> rfl

theorem interval (p : V2.Parking.Timing) :
    parking.interval (timing p) = ok p.interval ∧ parking.changed_only = ok false := by
  exact ⟨rfl, rfl⟩

theorem periodic (status : proto.message.Status) :
    parking.periodic status = ok (V2.Parking.periodic (running status)) := by
  simp [parking.periodic, proto.message.Status.Insts.CoreCmpPartialEqStatus.eq]
  cases status <;> simp [proto.message.Status.read_discriminant, running, V2.Parking.periodic]

theorem admission (limit : Nat) (s : V2.Parking.Schedule) (stopping changedOnly : Bool) :
    parking.admit (schedule limit s) stopping changedOnly =
      ok (V2.Parking.admit stopping changedOnly s) := by
  rcases s with ⟨_ | c, _⟩ <;> cases stopping <;> cases changedOnly <;> rfl

theorem parkIf (limit : Nat) (s : V2.Parking.Schedule) (stopping changed marked : Bool)
    (id : String) (held : Std.U64) (lookup : ShutdownCheck.Lookup) :
    parking.park_if ShutdownCheck.get (schedule limit s) stopping changed marked id held lookup =
      ok (V2.Shutdown.parkTarget (V2.Parking.admit stopping changed s) marked held (lookup id)) := by
  rcases s with ⟨_ | c, _⟩ <;> cases stopping <;> cases changed <;> cases marked <;>
    simp [parking.park_if, schedule, ShutdownCheck.get, V2.Shutdown.parkTarget, V2.Shutdown.stale,
      V2.Parking.admit, Shutdown.routineSave, core.option.Option.is_none,
      park_if.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      alloc.string.String.Insts.CoreCloneClone.clone] <;>
    cases lookup id <;>
    simp [apply_ite ok, core.result.Result.is_ok_and, Arc.ptr_eq,
      park_if.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]

theorem detach (session : entry.activation.Session) (limit : Nat) (s : V2.Parking.Schedule)
    (stopping : Bool) :
    (do
      let last ← entry.activation.last session
      if !last then ok false else
        let dirtyOnly ← parking.changed_only
        parking.admit (schedule limit s) stopping dirtyOnly) =
      ok (Activation.parkCandidate (Status.ofObservation
        (match session.body with | .Live _ => true | .Parked _ => false) session.exited_at)
        session.attached.val.length && !stopping) := by
  rw [ActivationProof.lastViewer]
  cases session.body <;>
    simp [ActivationProof.status, parking.changed_only, admission, V2.Parking.admit,
      Shutdown.routineSave] <;> cases stopping <;> simp <;> split <;> simp_all

theorem sameSchedule (limit wake start : Nat) (p : V2.Parking.Timing) (s : V2.Parking.Schedule)
    (room : ∀ c ∈ s.pending, Fits limit p c s.started)
    (req : parking.poll (schedule limit s) .Running (timing p) (instant limit wake) =
      ok (.Request true)) (clock : wake ≤ start) :
    parking.admit (schedule limit s) false true = ok true ∧ V2.Parking.timely p s start := by
  rw [poll _ _ _ _ _ room] at req
  have decisionEq := ok_injective req
  have request : V2.Parking.poll p true s wake = .request := by
    cases h : V2.Parking.poll p true s wake <;>
      simp [running, h, decision] at decisionEq ⊢
  rw [admission, V2.Parking.requestAdmitted _ _ _ request]
  exact ⟨rfl, V2.Parking.sameSchedule _ _ _ _ request clock⟩

theorem noClockRoom (limit : Nat) (p : V2.Parking.Timing) (c : V2.Parking.Changes)
    (started : Option Nat) (late : limit < c.latest + p.quiet) :
    (timing p).next_due (changes limit c) (started.map (instant limit)) = fail .panic := by
  simp [ParkTiming.next_due, changes, timing, CoreOpsArithAddDurationInstant.add, instant,
    Nat.not_le_of_lt late]

theorem ended (s : lifecycle.Session) (screen : Std.U64) (e : lifecycle.proto.message.Exit)
    (stamp : String) (drained : Std.U64) (stopping : Bool)
    {v c l xs ms} (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1)) :
    ∃ next actions, lifecycle.ended s screen e stamp drained stopping [] = ok (next, actions) ∧
      actions.drop 2 = if stopping then [] else
        match s.on_exit with
        | .Keep => [.Save screen]
        | .Remove => [.Erase s.id, .Defer s.id] := by
  obtain ⟨_, next, actions, _, call, effects⟩ :=
    Life.dispatch s screen e stamp drained stopping live fits revision reach total seq room
  refine ⟨next, actions, call, ?_⟩
  have h := congrArg (List.drop 2) effects
  rw [← List.map_drop] at h
  generalize actions.drop 2 = rest at *
  cases policy : s.on_exit <;> cases stopping <;>
    simp [Life.terminal, policy, Lifecycle.endPlan, List.map_eq_cons_iff] at h ⊢
  all_goals try exact h
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    cases a <;> simp [Life.action, Option.map_eq_some_iff] at ha
    cases b <;> simp [Life.action, Option.map_eq_some_iff] at hb
    simp_all
  · obtain ⟨a, rfl, ha⟩ := h
    cases a <;> simp [Life.action, Option.map_eq_some_iff] at ha
    rw [UScalar.eq_of_val_eq ha]

theorem edits (ids : Slice String) :
    parking.label_changed = ok (V2.Parking.changed .label) ∧
    parking.ack_changed ids = ok (V2.Parking.changed (.ack ids.val)) := by
  refine ⟨rfl, ?_⟩
  simp [parking.ack_changed, core.slice.Slice.is_empty, V2.Parking.changed]
  cases ids.val <;> simp

def edited {T : Type} (limit : Nat) (s : V2.Parking.Schedule) (result : T) :
    Option (Bool × V2.Parking.Schedule) → (Bool × Option (T × Option Bool)) × Session
  | none => ((false, none), schedule limit s)
  | some (immediate, next) =>
    ((true, some (result, if immediate then some true else none)), schedule limit next)

theorem edit {T : Type} (limit now : Nat) (s : V2.Parking.Schedule) (result : T)
    (stopping changed gone : Bool) (status : proto.message.Status) :
    parking.edit (schedule limit s) stopping (result, changed) gone status (instant limit now) =
      ok (edited limit s result (V2.Parking.edit stopping changed gone (running status) s now)) := by
  cases stopping <;> cases changed <;> cases gone <;>
    simp [parking.edit, touch, V2.Parking.edit, edited]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    proto.message.Status.Insts.CoreCmpPartialEqStatus.eq]
  cases status <;> simp [proto.message.Status.read_discriminant, running]

theorem labelOrAck {T : Type} (limit now : Nat) (s : V2.Parking.Schedule) (result : T)
    (ids : Option (Slice String)) (stopping gone : Bool) (status : proto.message.Status) :
    (do
      let changed ← match ids with
        | none => parking.label_changed
        | some xs => parking.ack_changed xs
      parking.edit (schedule limit s) stopping (result, changed) gone status (instant limit now)) =
    ok (edited limit s result (V2.Parking.edit stopping
      (V2.Parking.changed (match ids with | none => .label | some xs => .ack xs.val))
      gone (running status) s now)) := by
  cases ids with
  | none => simp [parking.label_changed, edit, V2.Parking.changed]
  | some xs => simp [(edits xs).2, edit]

def plan {R : Type} (path : Option (List String)) (label : String) (records : R) (id : String) :
    V2.Parking.Action → Plan R
  | .pair => .Capture id
  | .metadata => .Rewrite (path.getD []) label records
  | _ => .Skip

theorem beginSave {R : Type} (limit now : Nat) (s : V2.Parking.Schedule) (managed : Bool)
    (path : Option (List String)) (label : String) (records : R) (id : String) :
    parking.begin (schedule limit s) managed path label records id (instant limit now) =
      ok ((V2.Parking.beginSave managed path.isSome s now).map
        (plan path label records id) (schedule limit)) := by
  rcases s with ⟨_ | c, _⟩ <;> cases managed <;> cases path <;>
    simp [parking.begin, schedule, core.option.Option.take, core.option.Option.is_some,
      alloc.string.String.Insts.CoreCloneClone.clone, parking.std.path.PathBuf.Insts.CoreCloneClone.clone,
      V2.Parking.beginSave, plan]

def worker (session : shutdown.Session) : Result Shutdown.Save := do
  let a ← shutdown.worker session
  ok (match a with | .Remove => .remove | .Park => .parkLocked)

theorem workerSave (session : shutdown.Session) :
    worker session = ok (Shutdown.finalSave (Life.terminal session.session)) :=
  ShutdownCheck.save session

theorem finalSave {R : Type} (limit now : Nat) (s : V2.Parking.Schedule)
    (session : shutdown.Session) (managed : Bool)
    (path : Option (List String)) (label : String) (records : R) (id : String) :
    (do
      let request ← worker session
      match request with
      | .remove => ok (none, schedule limit s)
      | .parkLocked =>
        let (a, next) ← parking.begin (schedule limit s) managed path label records id (instant limit now)
        ok (some a, next)) =
        ok ((V2.Parking.finalSave (Shutdown.finalSave (Life.terminal session.session))
          managed path.isSome s now).map
          (fun a => match a with
                    | .delete => none
                    | _ => some (plan path label records id a)) (schedule limit)) := by
  rw [workerSave]
  cases Shutdown.finalSave (Life.terminal session.session) with
  | remove => simp [V2.Parking.finalSave]
  | parkLocked =>
    simp [beginSave, V2.Parking.finalSave]
    rcases s with ⟨_ | c, _⟩ <;> cases managed <;> cases path <;> rfl

theorem rewritten (limit now : Nat) (s : V2.Parking.Schedule) (success : Bool) :
    parking.rewritten (schedule limit s) (if success then .Ok () else .Err ()) (instant limit now) =
      ok (!success, schedule limit (V2.Parking.rewritten success s now)) := by
  cases success <;> simp [parking.rewritten, touch, V2.Parking.rewritten]

def finish {B F : Type} : Finish B F → V2.Parking.Completion Std.U64
  | .Skip => .skip
  | .Remove _ => .remove
  | .Warn _ e => .warn e
  | .Done _ => .saved

def writes {B F : Type} : Finish B F → Option (F × Nat × B)
  | .Skip => none
  | .Remove req | .Warn req _ | .Done req =>
    req.map fun (file, n, bytes) => (file, n.val, bytes)

def result {B F : Type} (r : Finish B F × Generation) : V2.Parking.Finish B F Std.U64 :=
  ⟨writes r.1, r.2.last_generation.val, finish r.1⟩

private theorem castTime (millis : Std.I64) :
    ∃ r, parking.U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from millis = ok r ∧
      (core.result.Result.unwrap_or r 0#u64).val = millis.val.toNat := by
  unfold parking.U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  split
  · refine ⟨.Ok (IScalar.hcast .U64 millis), by simp [lift], ?_⟩
    simp [core.result.Result.unwrap_or, IScalar.hcast_val_eq]
    rw [Int.emod_eq_of_lt] <;> scalar_tac
  · refine ⟨_, rfl, ?_⟩
    simp [core.result.Result.unwrap_or]
    scalar_tac

theorem captured {B F : Type} (last : Std.U64) (millis : Std.I64) (taken : V2.Parking.Capture B F Std.U64)
    (writeError : Option Std.U64) (gone : Bool)
    (bound : ∀ bytes file, taken = .ready bytes file → last.val < Std.U64.max) :
    ∃ r, parking.captured ⟨last⟩
      (match taken with
       | .failed e => .Err e
       | .skipped => .Ok none
       | .ready bytes file => .Ok (some (bytes, file))) millis
      (match writeError with | none => .Ok () | some e => .Err e) gone = ok r ∧
      result r = V2.Parking.captured last.val millis.val taken writeError gone := by
  cases taken with
  | skipped => exact ⟨_, rfl, rfl⟩
  | failed err => cases gone <;> exact ⟨_, rfl, rfl⟩
  | ready bytes file =>
    have room := bound bytes file rfl
    have fit : UScalar.inBounds .U64 (last.val + 1) := by scalar_tac
    let n : Std.U64 := UScalar.ofNatCore (last.val + 1) fit
    have add : last + 1#u64 = ok n := by
      change UScalar.tryMk .U64 (last.val + 1) = _
      rw [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr fit)]
      rfl
    have val : n.val = last.val + 1 := UScalar.ofNatCore_val_eq fit
    obtain ⟨r, cast, value⟩ := castTime millis
    let time := core.result.Result.unwrap_or r 0#u64
    have gen : (core.cmp.impls.OrdU64.max time n).val =
        V2.Parking.generation millis.val last.val := by
      simp only [core.cmp.impls.OrdU64.max, V2.Parking.generation]
      change time.val = _ at value
      split <;> scalar_tac
    cases gone <;> cases writeError <;>
      simp [parking.captured, cast, lift, add, V2.Parking.captured, result, writes, finish,
        ← show time = core.result.Result.unwrap_or r 0#u64 from rfl, gen]

theorem overflow (millis : Std.I64) (bytes file : Std.U64) (gone : Bool) :
    parking.captured ⟨18446744073709551615#u64⟩ (.Ok (some (bytes, file))) millis (.Ok ()) gone =
      fail .integerOverflow := by
  obtain ⟨r, cast, _⟩ := castTime millis
  have add : 18446744073709551615#u64 + 1#u64 = fail .integerOverflow := rfl
  simp [parking.captured, cast, add, lift]

def touches (limit : Nat) (s : Session) : List Nat → Result Session
  | [] => ok s
  | now :: rest => do
    let (_, next) ← s.touch (instant limit now)
    touches limit next rest

theorem history (limit : Nat) (s : V2.Parking.Schedule) (xs : List Nat) :
    touches limit (schedule limit s) xs = ok (schedule limit (xs.foldl V2.Parking.touch s)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [touches, touch, ih]

theorem retryFinal {T R : Type} (limit now start failed stop : Nat) (s : V2.Parking.Schedule)
    (session : shutdown.Session) (kept : (Life.terminal session.session).gone = false)
    (path : List String) (label id : String) (records : R) (reply : T) :
    (do
      let (response, dirty) ← parking.edit (schedule limit s) false (reply, true) false .Restored
        (instant limit now)
      let allowed ← parking.admit dirty false true
      let (attempt, cleared) ← parking.begin dirty false (some path) label records id
        (instant limit start)
      let (warn, retry) ← parking.rewritten cleared (.Err ()) (instant limit failed)
      let request ← worker session
      let (final, next) ← parking.begin retry false (some path) label records id (instant limit stop)
      ok (response, allowed, attempt, warn, request, final, next)) =
    ok ((true, some (reply, some true)), true, Plan.Rewrite path label records, true, .parkLocked,
      Plan.Rewrite path label records, schedule limit {s with pending := none}) := by
  simp [edit, V2.Parking.edit, running, edited, admission, beginSave, parking.rewritten, touch,
    workerSave, Shutdown.finalSave, kept, V2.Parking.beginSave, V2.Parking.touch,
    V2.Parking.admit, Shutdown.routineSave, plan]

namespace Example

theorem running :
    (do
      let p ← ParkTiming.Insts.CoreDefaultDefault.default
      let s ← Session.created (instant 60000000000 0)
      let (_, busy) ← s.touch (instant 60000000000 29000000000)
      let wait ← parking.poll busy .Running p (instant 60000000000 29999999999)
      let req ← parking.poll busy .Running p (instant 60000000000 30000000000)
      ok (wait, req)) = ok (Poll.Sleep (instant 60000000000 30000000000), Poll.Request true) := by
  have start := (initial 60000000000 0).2.1
  have room : ∀ c ∈ (V2.Parking.touch (V2.Parking.touch V2.Parking.clean 0) 29000000000).pending,
      Fits 60000000000 V2.Parking.defaults c none := by
    simp [Fits, V2.Parking.touch, V2.Parking.defaults, V2.Parking.second, V2.Parking.clean]
  simp [defaults, start, touch, poll _ _ _ _ _ room]
  exact ⟨rfl, rfl⟩

theorem marked :
    let dirty := V2.Parking.touch V2.Parking.clean 3
    let call := parking.park_if ShutdownCheck.get (schedule 10 dirty) false true true "s" 88#u64
    call (fun key => if key = "s" then some 88#u64 else none) = ok (some 88#u64) ∧
    call (fun _ => some 89#u64) = ok none ∧ call (fun _ => none) = ok none ∧
    parking.park_if ShutdownCheck.get (schedule 10 dirty) false true false "s" 88#u64
      (fun _ => none) = ok (some 88#u64) := by
  simp [parkIf, V2.Shutdown.parkTarget, V2.Shutdown.stale, V2.Parking.admit, Shutdown.routineSave, V2.Parking.touch]

theorem backwardClock :
    parking.captured ⟨3#u64⟩ (.Ok (some (42#u64, 19#u64))) (-1)#i64 (.Err 7#u64) false =
      ok (.Warn (some (19#u64, 4#u64, 42#u64)) 7#u64, ⟨4#u64⟩) := by
  have add : 3#u64 + 1#u64 = ok 4#u64 := rfl
  simp [parking.captured, parking.U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from,
    core.result.Result.unwrap_or, add, lift, core.cmp.impls.OrdU64.max]

end Example
end Parking

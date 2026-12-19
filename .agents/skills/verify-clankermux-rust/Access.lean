import Gate.Funs
import Gate.Names
import V2.Access
open Aeneas Aeneas.Std Result gate

namespace Admission

def level : V2.MethodAccess → proto.catalog.MethodAccess
  | .watch => .Watch
  | .interact => .Interact
  | .control => .Control

private theorem lookupStep (s : String) (m : V2.Method) (ms : List V2.Method) :
    ok (((m :: ms).find? fun n => s == n.name).map (fun n => level n.minAccess)) =
    if s = m.name then ok (some (level m.minAccess)) else
      ok ((ms.find? fun n => s == n.name).map (fun n => level n.minAccess)) := by
  by_cases h : s = m.name <;> simp [h]

theorem minimum (s : String) (bound : s.toByteArray.size ≤ Std.U32.max) :
    proto.catalog.method_access (toStr s bound) =
      ok (((V2.Method.parse s).map V2.Method.minAccess).map level) := by
  rw [Option.map_map]
  simp only [Function.comp_def]
  simp only [proto.catalog.method_access, Str.Insts.CoreCmpPartialEqStr.eq,
    bind_ok, decide_eq_true_eq, RustString.toStr_inj, V2.Method.parse, V2.Method.all,
    lookupStep]
  simp only [V2.Method.name]
  rfl

def handle (h : Handle) : V2.Access.OpenHandle :=
  ⟨h.session.map Session.id, h.read_only, h.task, h.ended⟩

theorem state (h : Handle) :
    h.state = ok (if h.task then .Finished else if h.ended then .Ending else .Open) := by
  simp [Handle.state, tokio.runtime.task.join.JoinHandle.is_finished,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, core.sync.atomic.AtomicBoolAlign1U8.load]
  split <;> first | rfl | split <;> rfl

private theorem sameId (x s : String) (b : s.toByteArray.size ≤ Std.U32.max) :
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq x (toStr s b) = ok (x == s) := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq
  split
  · congr 1; apply Bool.eq_iff_iff.mpr; simp [RustString.toStr_inj]
  · have ne : x ≠ s := by rintro rfl; contradiction
    simp [ne]

open Connection.permits.closure.Insts
abbrev candidate := CoreOpsFunctionFnMutTupleShared0HandleBool

private theorem candidateRun (h : Handle) (s : String) (b : s.toByteArray.size ≤ Std.U32.max) :
    CoreOpsFunctionFnMutTupleShared0HandleBool.call_mut (toStr s b) h =
      ok (V2.Access.OpenHandle.writes s (handle h), toStr s b) := by
  rcases h with ⟨i, r, w, e, t⟩
  cases r <;> cases t <;> cases e <;> cases w <;>
    simp [ChannelState.read_discriminant,
      CoreOpsFunctionFnMutTupleShared0HandleBool.call_mut, state, handle, V2.Access.OpenHandle.writes,
      ChannelState.Insts.CoreCmpPartialEqChannelState.eq, Handle.impl.session, alloc.sync.Weak.upgrade,
      core.option.Option.is_some_and,
      Connection.permits.closure.closure.Insts.CoreOpsFunctionFnOnceTupleArcMutexSessionBool.call_once,
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, std.sync.poison.mutex.Mutex.lock,
      core.result.Result.unwrap, std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
      sameId]

private theorem search (hs : List Handle) (s : String) (b : s.toByteArray.size ≤ Std.U32.max) :
    ∃ rest, seekValue candidate hs (toStr s b) =
      ok ((hs.map handle).any (V2.Access.OpenHandle.writes s), rest) := by
  induction hs with
  | nil => exact ⟨[], by rfl⟩
  | cons h hs ih =>
    obtain ⟨rest, ih⟩ := ih
    simp only [seekValue, candidateRun, bind_ok, List.map_cons, List.any_cons]
    cases h : V2.Access.OpenHandle.writes s (handle h)
    · exact ⟨rest, ih⟩
    · exact ⟨hs, by rfl⟩

def authority : Access → V2.Authority
  | .Control => .control
  | .Watch s => .watch s
  | .Interact s => .interact s

def sessionField (params : serde_json.value.Value) : Option String := do
  let .object fields := params | none
  let some (.text s) := fields (toStr "session") | none
  some s

def observed (c : Connection) : List V2.Access.OpenHandle :=
  (c.channels.entries.map Prod.snd).map handle

def small (o : Option String) : Prop :=
  ∀ s ∈ o, s.toByteArray.size ≤ Std.U32.max

open serde_json.value

private theorem target (v : Value) (b : small (sessionField v)) :
    ∃ s, Value.Insts.CoreOpsIndexIndexIValue.index
        (Shared0T.Insts.Serde_jsonValueIndexIndex Str.Insts.Serde_jsonValueIndexIndex)
        v (toStr "session") = ok s ∧
      (match sessionField v with
      | some t => ∃ h, s.as_str = ok (some (toStr t h))
      | none => s.as_str = ok none) := by
  cases v with
  | text | integer | other => exact ⟨.other, by simp [Value.Insts.CoreOpsIndexIndexIValue.index, Shared0T.Insts.Serde_jsonValueIndexIndex.index_into, Str.Insts.Serde_jsonValueIndexIndex.index_into], rfl⟩
  | object f =>
    refine ⟨(f (toStr "session")).getD .other, ?_, ?_⟩
    · simp [Value.Insts.CoreOpsIndexIndexIValue.index, Shared0T.Insts.Serde_jsonValueIndexIndex.index_into, Str.Insts.Serde_jsonValueIndexIndex.index_into]
    cases h : f (toStr "session") with
    | none => simp [sessionField, h, Option.getD, Value.as_str]
    | some field =>
      cases field <;>
        simp [sessionField, h, Option.getD, Value.as_str, small] at b ⊢
      simp [alloc.string.String.as_str, b]

private theorem scopedName (s : String) :
    (if s = "inspect" then ok true else if s = "read" then ok true else
      if s = "tail" then ok true else if s = "send" then ok true else ok false) =
    ok (V2.Access.scopedMethod s) := by
  unfold V2.Access.scopedMethod
  cases e : V2.Method.parse s with
  | none =>
    have ne (m : V2.Method) : s ≠ m.name := by
      intro h
      cases (e.symm.trans ((V2.Method.parse_iff s m).mpr h.symm))
    exact (ite_eq_right (ne .inspect)).trans ((ite_eq_right (ne .read)).trans
      ((ite_eq_right (ne .tail)).trans (ite_eq_right (ne .send))))
  | some m =>
    have n := (V2.Method.parse_iff s m).mp e
    subst s
    cases m <;> rfl

private theorem neq (x y : String) (bx : x.toByteArray.size ≤ Std.U32.max) (by' : y.toByteArray.size ≤ Std.U32.max) :
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr))
      (some (toStr x bx)) (some (toStr y by')) = ok (decide (x ≠ y)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.cmp.impls.PartialEqShared.eq, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    Str.Insts.CoreCmpPartialEqStr.eq, RustString.toStr_inj]

private theorem missing (s : Str) :
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) none (some s) = ok true := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem permits (c : Connection) (r : proto.message.Request Value)
    (methodSize : r.method.toByteArray.size ≤ Std.U32.max)
    (scopeSize : small (authority c.access).scope)
    (targetSize : small (sessionField r.params)) :
    c.permits r = ok (V2.Access.permits (authority c.access) (observed c) r.method
      (sessionField r.params)) := by
  obtain ⟨v, index, field⟩ := target r.params targetSize
  have nm : alloc.string.String.as_str r.method = ok (toStr r.method methodSize) := by
    simp only [alloc.string.String.as_str, dite_eq_left methodSize]
  simp only [Connection.permits, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, nm,
    minimum, index, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_eq_true_eq,
    RustString.toStr_inj, scopedName]
  cases a : c.access
  · simp [Access.session, authority, V2.Access.permits, V2.Access.inScope, V2.Authority.scope]
  all_goals
    rename_i scope
    cases scope
    case' none =>
      simp only [Access.session, core.option.Option.as_deref, bind_ok, authority, V2.Access.permits,
        V2.Access.inScope, V2.Authority.scope, Bool.true_and]
    case' some s =>
      have bound : s.toByteArray.size ≤ Std.U32.max := scopeSize s (by simp [a, authority, V2.Authority.scope])
      have ts : alloc.string.String.as_str s = ok (toStr s bound) := by
        simp only [alloc.string.String.as_str, dite_eq_left bound]
      simp only [Access.session, core.option.Option.as_deref, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
        ts, bind_ok, authority, V2.Access.permits, V2.Access.inScope, V2.Authority.scope]
      cases V2.Access.scopedMethod r.method <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte]
  all_goals
    cases eq : sessionField r.params <;> rw [eq] at field
    case' none => try simp only [field, missing, bind_ok]
    case' some =>
      obtain ⟨t, field⟩ := field
      obtain ⟨rest, seen⟩ := search (c.channels.entries.map Prod.snd) _ t
      simp only [field, bind_ok, neq, std.collections.hash.map.HashMap.values,
        core.iter.traits.iterator.Iterator.any.default, seen, observed]
  all_goals
    cases (V2.Method.parse r.method).map V2.Method.minAccess with
    | none => simp
    | some l => cases l <;> simp [level] <;> split <;> rename_i h <;> simp [h]

theorem localSend (c : Connection) (r : proto.message.Request Value)
    (scope : Option String) (s : String)
    (role : c.access = .Interact scope) (cmd : r.method = "send")
    (arg : sessionField r.params = some s) (hs : small scope)
    (bound : s.toByteArray.size ≤ Std.U32.max) :
    c.permits r = ok true ↔
      (scope = none ∨ scope = some s) ∧ ∃ ch h, (ch,h) ∈ c.channels.entries ∧
        h.read_only = false ∧ h.task = false ∧ h.ended = false ∧
        ∃ t, h.session = some t ∧ t.id = s := by
  rw [permits c r (by rw [cmd, U32.max_eq]; decide +kernel) (by rw [role]; exact hs)
    (by rw [arg]; exact fun _ e => (Option.mem_some_iff.mp e).symm ▸ bound), role, cmd, arg]
  simp [authority, V2.Access.sameConnection, observed, handle]

theorem onChannel (c : Connection) (ch : Std.U32) :
    c.handle ch = ok (((c.channels.entries.find? fun e => e.1.val == ch.val).map Prod.snd).filter
      fun h => !h.task && !h.ended) := by
  simp only [Connection.handle, std.collections.hash.map.HashMap.get, bind_ok]
  cases (c.channels.entries.find? fun e => e.1.val == ch.val) with
  | none => rfl
  | some e =>
    rcases e with ⟨_, i, r, w, e, t⟩
    cases e <;> cases t <;> simp [core.option.Option.filter,
      Connection.handle.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0HandleBool.call_once,
      state, ChannelState.Insts.CoreCmpPartialEqChannelState.eq, ChannelState.read_discriminant, Option.filter]

def writeTarget : Writable → V2.Access.Write
  | .Ok id s => .writable id.val s.id
  | .Missing => .missing
  | .ReadOnly => .readOnly

theorem write (c : Connection) (ch : Std.U32) :
    ∃ target, c.writable ch = ok target ∧ writeTarget target =
      V2.Access.channelWrite ((c.channels.entries.find? fun e => e.1.val == ch.val).map
        fun e => (e.2.id.val, handle e.2)) := by
  rw [Connection.writable, onChannel, bind_ok]
  cases c.channels.entries.find? (fun e => e.1.val == ch.val) with
  | none => exact ⟨.Missing, rfl, rfl⟩
  | some pair =>
    rcases pair with ⟨_, i, r, w, e, t⟩
    cases r <;> cases t <;> cases e <;> cases w <;>
      simp [Option.filter, Handle.impl.session, alloc.sync.Weak.upgrade, writeTarget,
        V2.Access.channelWrite, handle]

def error : proto.message.ErrorCode → V2.ErrorCode
  | .ProtocolError => .protocolError
  | .VersionMismatch => .versionMismatch
  | .InvalidRequest => .invalidRequest
  | .LimitExceeded => .limitExceeded
  | .NoSuchSession => .noSuchSession
  | .NoSuchAttachment => .noSuchAttachment
  | .NotRunning => .notRunning
  | .Running => .running
  | .SignalFailed => .signalFailed
  | .EngineMismatch => .engineMismatch
  | .ChannelInUse => .channelInUse
  | .ReadOnly => .readOnly
  | .InputOverflow => .inputOverflow
  | .TooSlow => .tooSlow
  | .Cancelled => .cancelled
  | .ScopeUnavailable => .scopeUnavailable
  | .Internal => .internal

theorem errorName (e : proto.message.ErrorCode) :
    (error e).name = Gate.serializedName e := by
  cases e <;> decide

theorem opening (c : Connection) (channel : Std.U32) (p : proto.message.Open)
    (scopeSize : small (authority c.access).scope) :
    ∃ out, c.open_access channel p = ok out ∧
      match out with
      | .Err (ch, e) => ch = channel ∧
        V2.Access.openDecision (authority c.access) p.session p.read_only = .error (error e)
      | .Ok q => q = {p with read_only := q.read_only} ∧
        V2.Access.openDecision (authority c.access) p.session p.read_only = .ok q.read_only := by
  cases a : c.access
  · simp [Connection.open_access, a, authority, Access.session, V2.Access.openDecision,
      V2.Authority.scope]
  all_goals
    rename_i scope
    cases scope with
    | none => simp [Connection.open_access, a, authority, Access.session, core.option.Option.as_deref,
        V2.Access.openDecision, V2.Authority.scope]
    | some s =>
      have bs : s.toByteArray.size ≤ Std.U32.max := scopeSize s (by simp [a, authority, V2.Authority.scope])
      have ts : alloc.string.String.as_str s = ok (toStr s bs) := by
        simp only [alloc.string.String.as_str, dite_eq_left bs]
      simp only [Connection.open_access, a, Access.session, core.option.Option.as_deref,
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, ts, bind_ok,
        alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne, sameId]
      by_cases h : s = p.session <;>
        simp [h, Ne.symm, authority, error, V2.Access.openDecision, V2.Authority.scope]

theorem keep (e : proto.message.ErrorCode) : keeps_attachment e = ok (error e).keepsAttachment := by
  unfold keeps_attachment proto.message.KEEPS_ATTACHMENT
  cases e <;>
    simp [core.slice.Slice.contains, Array.val_to_slice, Array.make, Array.from_val, List.anyM,
      proto.message.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq, proto.message.ErrorCode.read_discriminant,
      error, V2.ErrorCode.keepsAttachment] <;> first | rfl | rw [map_eq_bind_pure_comp, bind_tc_ok]; rfl

abbrev Request := proto.message.Request Value
abbrev Outcome := core.result.Result Request (Std.I64 × proto.message.ErrorCode)

def project (r : Request) : V2.Access.RequestHead :=
  ⟨r.id.val, r.method, sessionField r.params⟩

def decision : Outcome → V2.Access.Decision
  | .Ok r => .dispatch r.id.val
  | .Err (id, code) => .reject id.val (error code)

def bounded (c : Connection) (r : Request) : Prop :=
  r.method.toByteArray.size ≤ Std.U32.max ∧ small (authority c.access).scope ∧
    small (sessionField r.params)

theorem admit (c : Connection) (r : Request) (b : bounded c r) :
    ∃ out, c.admit r = ok out ∧ (∀ forwarded, out = .Ok forwarded → forwarded = r) ∧
      decision out = V2.Access.admit (authority c.access) (observed c) (project r) := by
  rw [Connection.admit, permits c r b.1 b.2.1 b.2.2, bind_ok]
  unfold V2.Access.admit project
  split <;> simp [decision, error, *]

theorem trace (xs : List (Connection × Request)) (bounds : ∀ p ∈ xs, bounded p.1 p.2) :
    ∃ out, xs.mapM (fun p => p.1.admit p.2) = ok out ∧
      out.map decision =
        xs.map (fun (c, r) => V2.Access.admit (authority c.access) (observed c) (project r)) := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p tail ih =>
    obtain ⟨first, one, _, choice⟩ := admit p.1 p.2 (bounds p (by simp))
    obtain ⟨rest, many, choices⟩ := ih (fun q h => bounds q (by simp [h]))
    refine ⟨first :: rest, ?_, by simp [choice, choices]⟩
    rw [List.mapM_cons, one, bind_tc_ok, many, bind_tc_ok]
    rfl

namespace Example

def interact (c : Connection) (writable : Bool) : Connection :=
  ⟨c.registry, c.hello, c.subscribed, .Interact (some "A"), ⟨[(1#u32, ⟨9#u64, !writable, some ⟨"A"⟩, false, false⟩)]⟩⟩

def send : Request :=
  ⟨4#i64, "send", .object fun k => if k = toStr "session" then some (.text "A") else none⟩

theorem choices (c : Connection) :
    (interact c true).admit send = ok (.Ok send) ∧
    (interact c false).admit send = ok (.Err (send.id, .ReadOnly)) ∧
    (interact c true).writable 1#u32 = ok (.Ok 9#u64 ⟨"A"⟩) := by
  have size (w : Bool) : bounded (interact c w) send := by
    simp [bounded, interact, authority, V2.Authority.scope, send, sessionField, small, U32.max_eq]
    decide +kernel
  have check (w : Bool) := permits (interact c w) send (size w).1 (size w).2.1 (size w).2.2
  simp only [Connection.admit, check, bind_ok]
  refine ⟨?_, ?_, ?_⟩
  all_goals simp [authority, interact, send, sessionField, observed, handle, V2.Access.sameConnection,
    Connection.writable, onChannel, List.find?, Option.filter, Handle.impl.session, alloc.sync.Weak.upgrade]

end Example
end Admission

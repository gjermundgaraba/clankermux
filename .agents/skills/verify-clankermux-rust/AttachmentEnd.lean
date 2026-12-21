import V2.AttachmentEnd
import AttachmentEndModel.Funs
import Life
import PagesCopies

open Aeneas Aeneas.Std Result closing V2.AttachmentEnd
namespace AttachmentEnd

abbrev Attempt := Std.U64 × Std.U64 × Ending
abbrev Trace := alloc.vec.Vec Attempt

def viewer (a : Attachment) : Viewer :=
  ⟨a.id.val, a.finished, a.close.map UScalar.val⟩

def viewers (s : Session) := s.attached.val.map viewer

def attempt (r : proto.message.ClosedReason) (id : Route) : Route × Ending :=
  (id, .Closed ⟨r, none⟩)

def observe (x : Attempt) : Route × Ending := ((x.1.val, x.2.1.val), x.2.2)

private theorem scan (xs : List Attachment) (i : Nat) :
    ∃ n, scanAll
      Session.attachments_finished.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool
      xs i () = ok (explicit (xs.map viewer), n) := by
  induction xs generalizing i with
  | nil => exact ⟨i, rfl⟩
  | cons a xs ih =>
    obtain ⟨n, rest⟩ := ih (i+1)
    rw [scanAll]
    cases h : a.finished <;>
      simp [Session.attachments_finished.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool,
        Session.attachments_finished.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut,
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, closing.core.sync.atomic.AtomicBoolAlign1U8.load,
        explicit, viewer, h] at rest ⊢
    exact ⟨n, rest⟩

theorem allFinished (s : Session) :
    s.attachments_finished = ok (explicit (viewers s)) := by
  obtain ⟨n, rest⟩ := scan s.attached.val 0
  simp [Session.attachments_finished, alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, rest, viewers]

private theorem visit (f : core.ops.function.Fn Unit Attachment Bool) (onlyFinished : Bool)
    (test : ∀ a, f.call () a = ok (!onlyFinished || a.finished))
    (r : proto.message.ClosedReason) (s : Slice Attachment) (i : Nat) (xs : List Attachment)
    (remaining : s.val.drop i = xs) (acc : Trace)
    (space : acc.val.length + xs.length ≤ Std.Usize.max) :
    ∃ out, Session.close_attachments_where_loop f ⟨s,i⟩ r () acc = ok out ∧
      out.val.map observe = acc.val.map observe ++
        (targets onlyFinished (xs.map viewer)).map (attempt r) := by
  unfold Session.close_attachments_where_loop
  induction xs generalizing i acc with
  | nil =>
    rw [List.drop_eq_nil_iff] at remaining
    refine ⟨acc, ?_, by simp [targets]⟩
    rw [loop.eq_1]
    simp [Session.close_attachments_where_loop.body, core.slice.iter.IteratorSliceIter.next,
      not_lt.mpr remaining]
  | cons a xs ih =>
    have lt : i < s.val.length := by
      have := congrArg List.length remaining
      simp at this
      omega
    have he : s[i] = a := by
      have := congrArg List.head? remaining
      simpa [lt] using this
    have ht : s.val.drop (i+1) = xs := by rw [← List.drop_drop, remaining]; rfl
    simp only [List.length_cons] at space
    rw [loop.eq_1]
    have skip := ih (i+1) ht acc (by omega)
    simp [Session.close_attachments_where_loop.body, core.slice.iter.IteratorSliceIter.next, lt]
    erw [he, test]
    cases b : (!onlyFinished || a.finished) with
    | false =>
      simpa [targets, viewer, b] using! skip
    | true =>
      cases c : a.close with
      | none => simpa [Session.close_attachments_where_loop.body, core.slice.iter.IteratorSliceIter.next,
          closing.alloc.sync.Weak.upgrade, targets, viewer, List.filterMap_cons, Viewer.route, c, b] using skip
      | some u =>
        obtain ⟨more, push, appended⟩ :=
          specResult (acc.push_spec (a.id, u, .Closed ⟨r, none⟩) (by omega))
        obtain ⟨out, call, result⟩ := ih (i+1) ht more (by simp [appended]; omega)
        refine ⟨out, ?_, ?_⟩
        · simpa [Session.close_attachments_where_loop.body, core.slice.iter.IteratorSliceIter.next,
            closing.alloc.sync.Weak.upgrade, push] using call
        · simp [result, targets, viewer, Viewer.route, observe, appended, attempt, b, c]

def Sent (xs : Trace) (ids : List Route) (r : proto.message.ClosedReason) :=
  xs.val.map observe = ids.map (attempt r)

private theorem select (f : core.ops.function.Fn Unit Attachment Bool) (onlyFinished : Bool)
    (test : ∀ a, f.call () a = ok (!onlyFinished || a.finished))
    (r : proto.message.ClosedReason) (s : Session) :
    ∃ out, Session.close_attachments_where f s r () = ok out ∧
      Sent out (targets onlyFinished (viewers s)) r := by
  have h := visit f onlyFinished test r (alloc.vec.Vec.deref s.attached) 0 s.attached.val
    (by simp [alloc.vec.Vec.deref]) (alloc.vec.Vec.new Attempt) (by simp)
  simpa [Session.close_attachments_where, Sent, viewers,
    closing.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
    using h

theorem closeFinished (s : Session) (r : proto.message.ClosedReason) :
    ∃ out, s.close_finished_attachments r = ok out ∧ Sent out (targets true (viewers s)) r :=
  select Session.close_finished_attachments.closure.Insts.CoreOpsFunctionFnTupleShared0AttachmentBool
    true (fun a => by
      simp [Session.close_finished_attachments.closure.Insts.CoreOpsFunctionFnTupleShared0AttachmentBool.call,
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, closing.core.sync.atomic.AtomicBoolAlign1U8.load]) r s

theorem closeAll (s : Session) (r : proto.message.ClosedReason) :
    ∃ out, s.close_attachments r = ok out ∧ Sent out (targets false (viewers s)) r :=
  select Session.close_attachments.closure.Insts.CoreOpsFunctionFnTupleShared0AttachmentBool
    false (fun _ => rfl) r s

def statusOf (s : Session) :=
  V2.Status.ofObservation (match s.body with | .Live _ => true | .Parked _ => false) s.exited_at

theorem gate (stop : Bool) (state : lifecycle.State) (id : Str) (sessions : Nat → Session) :
    let slot := Life.slot (state.sessions id)
    let guard := removeGuard stop (slot.screen.map (statusOf ∘ sessions))
    if stop then
      closing.gate stop = ok (.Err (.Internal, decodeStr (toStr "server stopping"))) ∧ guard = some .internal
    else
      closing.gate stop = ok (.Ok ()) ∧ Life.lookup state id (V2.Lifecycle.get slot) ∧
        match slot.screen with
        | none => guard = some .noSuchSession
        | some h => guard = if statusOf (sessions h) = .running then some .running else none := by
  intro slot guard
  cases stop
  · refine ⟨rfl, Life.get state id, ?_⟩
    unfold guard
    cases slot.screen with
    | none => rfl
    | some h =>
      simp only [Option.map_some, Function.comp_apply]
      cases statusOf (sessions h) <;> rfl
  · refine ⟨?_, rfl⟩
    simp [closing.gate, core.convert.IntoFrom.into, closing.alloc.string.String.Insts.CoreConvertFromShared0Str.from]

def reasonOf : proto.message.ClosedReason → Reason
  | .Closed => .closed
  | .Detached => .detached
  | .Removed => .removed
  | .Stopping => .stopping

def notice (code : proto.message.ErrorCode → V2.ErrorCode) : Ending → Notice
  | .Closed c => .closed (reasonOf c.reason) c.message
  | .Error e msg => .error (code e) msg

private theorem decision (s : Locked) (sweep : Session) (id : Str) :
    let call := closing.remove s sweep id
    if statusOf s.session = .running then
      call = ok (.Err (.Running, decodeStr (toStr "session is running")), s)
    else if explicit (viewers s.session) then
      call = ok (.Ok (.Now (decodeStr id) s.exit_publication, alloc.vec.Vec.new Attempt), s)
    else
      ∃ out, call = ok (.Ok (.AfterGrace (decodeStr id) s.exit_publication, out),
        {s with session := {s.session with removed := true}}) ∧
        Sent out (targets true (viewers sweep)) .Removed := by
  obtain ⟨out, close, targets⟩ := closeFinished sweep .Removed
  have copy : closing.core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU64
      s.exit_publication = ok s.exit_publication := by
    cases s.exit_publication <;> simp [closing.core.option.Option.Insts.CoreCloneClone.clone]
  cases h : explicit (viewers s.session) <;> cases body : s.session.body <;>
    cases ended : s.session.exited_at <;>
    simp [closing.remove, Session.status, statusOf, V2.Status.ofObservation, copy,
      body, ended, proto.message.Status.Insts.CoreCmpPartialEqStatus.eq, proto.message.Status.read_discriminant,
      h, allFinished, close, alloc.string.ToString.Blanket.to_string,
      core.convert.IntoFrom.into, closing.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      targets]

theorem requested (s : Locked) (sweep : Session) (id : Str) (now : Nat) (limits : closing.proto.limits.Limits) :
    let call := closing.remove s sweep id
    let wait := graceNs limits.remove_grace.val
    closing.grace limits = ok wait ∧
    match removeGuard false (some (statusOf s.session)) with
    | some .running => call = ok (.Err (.Running, decodeStr (toStr "session is running")), s)
    | some _ => False
    | none =>
      match request now wait (viewers s.session) with
      | .retire => call = ok (.Ok (.Now (decodeStr id) s.exit_publication, alloc.vec.Vec.new Attempt), s)
      | .defer deadline false =>
        deadline = now + wait ∧ ∃ out, call = ok (.Ok (.AfterGrace (decodeStr id) s.exit_publication, out),
          {s with session := {s.session with removed := true}}) ∧
          Sent out (targets true (viewers sweep)) .Removed
      | _ => False := by
  refine ⟨rfl, ?_⟩
  cases status : statusOf s.session <;> cases h : explicit (viewers s.session) <;>
    simpa [removeGuard, request, status, h] using decision s sweep id

theorem explicitTicket {s : Locked} {sweep : Session} {id : Str} {ticket : When} {out : Trace} {next : Locked}
    (call : closing.remove s sweep id = ok (.Ok (ticket, out), next)) :
    statusOf s.session ≠ .running ∧ next.exit_publication = s.exit_publication ∧
      (ticket = .Now (decodeStr id) s.exit_publication ∨
       ticket = .AfterGrace (decodeStr id) s.exit_publication) := by
  have h := decision s sweep id
  simp [call] at h
  split at h
  · obtain ⟨stopped, now, _, rfl⟩ := h
    exact ⟨stopped, rfl, .inl now⟩
  · obtain ⟨stopped, deferred, rfl, _⟩ := h
    exact ⟨stopped, rfl, .inr deferred⟩

theorem expiryTicket (stop : Bool) (id : String) (publication : Option Std.U64) :
    closing.timer stop id publication = ok (if stop then none else some (.Now id publication)) := by
  cases stop <;> rfl

theorem deferredExpiry {s : Locked} {sweep : Session} {id : Str} {key : String}
    {publication : Option Std.U64} {out : Trace} {next : Locked}
    (call : closing.remove s sweep id = ok (.Ok (.AfterGrace key publication, out), next)) (stop : Bool) :
    closing.timer stop key publication =
      ok (if stop then none else some (.Now (decodeStr id) s.exit_publication)) := by
  obtain ⟨_, _, ticket⟩ := explicitTicket call
  simp at ticket
  rw [expiryTicket, ticket.1, ticket.2]

theorem contenders (id : Str) (publication : Std.U64) :
    let rows : alloc.vec.Vec Attachment := .from [⟨1#u64, some 9#u64, false⟩] (by simp; scalar_tac)
    let s : Locked := ⟨⟨.Live (), some "now", false, rows⟩, some publication⟩
    let now := When.Now (decodeStr id) (some publication)
    ∃ marked out,
      closing.remove s s.session id = ok (.Ok (.AfterGrace (decodeStr id) (some publication), out), marked) ∧
      marked.session.removed = true ∧ marked.exit_publication = some publication ∧
      let drained := {marked with session := {marked.session with attached := alloc.vec.Vec.new Attachment}}
      closing.remove drained drained.session id = ok (.Ok (now, alloc.vec.Vec.new Attempt), drained) ∧
      closing.timer false (decodeStr id) (some publication) = ok (some now) := by
  intro rows s now
  have first := decision s s.session id
  obtain ⟨out, first, _⟩ := first
  refine ⟨_, out, first, rfl, rfl, ?_⟩
  intro drained
  exact ⟨decision drained drained.session id, deferredExpiry first false⟩

theorem stopped (s : Session) :
    ∃ out, closing.stop s = ok out ∧ Sent out (targets false (viewers s)) .Stopping ∧
      reasonOf .Stopping = .stopping := by
  obtain ⟨out, call, selected⟩ := closeAll s .Stopping
  exact ⟨out, call, selected, rfl⟩

open V2.Lifecycle

def sendRemoval (sessions : Nat → Session) : RemovePlan → Result (List (Route × Ending))
  | .close h true => do
    let live := sessions h
    let out ← Session.close_attachments {live with removed := true} .Removed
    ok (out.val.map observe)
  | .close _ false => fail .panic
  | _ => ok []

private theorem mapOk {α β : Type} (f : α → β) (x : α) : f <$> ok x = ok (f x) := by
  change (ok x >>= fun y => ok (f y)) = _
  simp

theorem retired (s : lifecycle.State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max)
    (sessions : Nat → Session) :
    let key := toStr id fits
    let plan := removePlan id (Life.slot (s.sessions key))
    ∃ next effects batches, lifecycle.remove_now s id [] = ok (next, effects) ∧
      Life.unchanged s next key ∧ (Life.slot (next.sessions key), effects.map Life.removed) = plan ∧
      (effects.map Life.removed).mapM (sendRemoval sessions) = ok batches ∧
      batches.flatten = (plan.2.flatMap (audience (viewers ∘ sessions))).map (attempt .Removed) ∧
      ∀ listing sweep now wait checked, listing.slot = Life.slot (s.sessions key) →
        (∀ v ∈ checked, v.finished = true) →
        let action := beginPlan id listing (viewers ∘ sessions) sweep (request now wait checked)
        action.1 = {listing with
          slot := Life.slot (next.sessions key)
          park := listing.park && !(effects.map Life.removed).contains (.erase id)} ∧
          action.2.map (attempt .Removed) = batches.flatten := by
  intro key plan
  obtain ⟨next, effects, call, same, result⟩ := Life.removeNow s id fits
  refine ⟨next, effects, ?_⟩
  have projected : effects.map Life.removed = plan.2 := congrArg Prod.snd result
  suffices ∃ batches, plan.2.mapM (sendRemoval sessions) = ok batches ∧
      batches.flatten = (plan.2.flatMap (audience (viewers ∘ sessions))).map (attempt .Removed) by
    obtain ⟨batches, batch, flat⟩ := this
    refine ⟨batches, call, same, result, by rw [projected, batch], flat, ?_⟩
    intro listing sweep now wait checked slot finished
    rw [(immediate now wait checked).mpr finished]
    simp only [beginPlan, V2.AttachmentEnd.retire, slot, flat, projected,
      show Life.slot (next.sessions key) = plan.1 from congrArg Prod.fst result]
    exact ⟨rfl, rfl⟩
  simp only [plan, removePlan, V2.Lifecycle.retire]
  cases h : (Life.slot (s.sessions key)).screen with
  | none => exact ⟨[], rfl, rfl⟩
  | some screen =>
    obtain ⟨out, sent, trace⟩ := closeAll {sessions screen with removed := true} .Removed
    simp [List.mapM_cons, mapOk, sendRemoval, sent, audience, Sent, viewers] at trace ⊢
    exact trace

theorem elapsed (stop : Bool) (id : String) (deadline now : Nat)
    (expired : deadline ≤ now) (auto : Bool) (publication : Option Std.U64) :
    closing.timer stop id publication =
      ok (if due stop now (.defer deadline auto) then some (.Now id publication) else none) := by
  cases stop <;> simp [due, expired, closing.timer]

theorem cleanup (s : lifecycle.Session) (screen : Std.U64) (e : lifecycle.proto.message.Exit)
    (stamp : String) (drained : Std.U64) (stopping : Bool)
    {v c l xs ms} (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1))
    (now : Nat) (limits : closing.proto.limits.Limits) (wakeStopping : Bool) :
    let grace := graceNs limits.remove_grace.val
    closing.grace limits = ok grace ∧
    let plan := endPlan screen.val drained.val s.id (Life.terminal s).onExit stopping (Life.exit e)
    ∃ next actions, lifecycle.ended s screen e stamp drained stopping [] = ok (next, actions) ∧
      actions.map Life.action = plan.map some ∧
      (match (actions.map Life.action).getLast?.join with
       | some (.defer id) => closing.timer wakeStopping id none
       | _ => ok none) =
        ok (if due wakeStopping (now + grace) (onExit now grace plan) then some (.Now s.id none) else none) := by
  intro grace
  refine ⟨rfl, ?_⟩
  intro plan
  obtain ⟨_, next, actions, _, call, result⟩ :=
    Life.dispatch s screen e stamp drained stopping live fits revision reach total seq room
  refine ⟨next, actions, call, result, ?_⟩
  rw [result]
  cases policy : (Life.terminal s).onExit <;> cases stopping <;>
    simp [plan, policy, endPlan, onExit, due, elapsed wakeStopping s.id (now + grace)
      (now + grace) (Nat.le_refl _) true none]

theorem closeRequest (code : proto.message.ErrorCode → V2.ErrorCode)
    (e : proto.message.ErrorCode) (msg : String) :
    (∃ n, closing.close = ok n ∧ notice code n = clientClose) ∧
    closing.error e msg = ok (.Error e msg) :=
  ⟨⟨.Closed ⟨.Closed, none⟩, rfl, rfl⟩, rfl⟩

def drain : List Ending → Result (List Ending)
  | [] => ok []
  | x :: xs => do
    let front ← closing.surplus x
    let rest ← drain xs
    ok (front.toList ++ rest)

def queuedError : Ending → Bool
  | .Error .. => true
  | .Closed _ => false

private theorem drained (code : proto.message.ErrorCode → V2.ErrorCode) (pending : List Ending) :
    drain pending = ok (pending.filter queuedError) ∧
      (pending.filter queuedError).map (notice code) =
        (pending.map (notice code)).filter V2.AttachmentEnd.surplus := by
  induction pending with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    cases e <;> simp [drain, closing.surplus, ih.1, queuedError, notice,
      V2.AttachmentEnd.surplus, ih.2, List.filter_cons]

theorem received (code : proto.message.ErrorCode → V2.ErrorCode) (head : Option Ending)
    (pending : List Ending) :
    let first := head.map (notice code)
    let tail := pending.filter queuedError
    let frames := (head.toList ++ tail).map (notice code)
    ∃ e removed, End.received head = ok e ∧ closing.winner e = ok (removed, head) ∧
      (removed = true ↔ ∃ msg, first = some (.closed .removed msg)) ∧
      drain pending = ok tail ∧
      frames = endingFrames first (pending.map (notice code)) ∧
      (first.all Notice.ends → ∀ later : List Winner,
        finish (later.foldl receive (receive .active first)) (pending.map (notice code)) =
          (.finished first, frames)) := by
  intro first tail frames
  obtain ⟨call, result⟩ := drained code pending
  have trace : frames = endingFrames first (pending.map (notice code)) := by
    cases head <;> simp [frames, first, tail, endingFrames, result]
  suffices ∃ e removed, End.received head = ok e ∧ closing.winner e = ok (removed, head) ∧
      (removed = true ↔ ∃ msg, first = some (.closed .removed msg)) by
    obtain ⟨e, removed, h, c, r⟩ := this
    refine ⟨e, removed, h, c, r, call, trace, fun ends later => ?_⟩
    rw [trace]
    exact (oneWinner first ends later _ []).1
  rcases head with _ | (⟨r, m⟩ | ⟨_, _⟩)
  all_goals try cases r
  all_goals simp [first, notice, reasonOf, End.received, closing.core.option.Option.map_or,
    P.Insts.CoreOpsFunctionFnOnceTupleEndingEnd.call_once, End.Frame.constructor, closing.winner]

theorem registryId (p : proto.message.DetachParams) (a : Attachment) :
    lookup a p = ok ((viewer a).id == p.channel.val) := by
  simp [lookup, viewer]
  apply Bool.eq_iff_iff.mpr
  simp
  constructor
  · intro h; rw [h]
  · intro h; scalar_tac

private theorem cap (i : Std.U64) :
    ∃ j, proto.limits.cap i = ok j ∧ j.val = min i.val Std.Usize.max :=
  markerCap i

theorem reasonLimit (p : proto.message.DetachParams) (limit : Std.U64)
    (fits : ∀ s ∈ p.reason, s.utf8ByteSize ≤ Std.Usize.max) :
    closing.reason p limit =
      ok (if p.reason.any (·.utf8ByteSize > limit.val) then
            .Err (.LimitExceeded, decodeStr (toStr "reason too long")) else .Ok ()) := by
  obtain ⟨j, call, bounded⟩ := cap limit
  cases e : p.reason with
  | none => simp [closing.reason, e, core.option.Option.as_ref, core.option.Option.is_some_and]
  | some s =>
    have room := fits s (by simp [e])
    have checked : UScalar.inBounds .Usize s.utf8ByteSize := by
      scalar_tac
    have read : alloc.string.String.len s = ok (UScalar.ofNatCore s.utf8ByteSize checked) := by
      rw [alloc.string.String.len, UScalar.tryMk, UScalar.tryMkOpt,
        dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr checked)]
      rfl
    simp [closing.reason, e, core.option.Option.as_ref, core.option.Option.is_some_and,
      closing.reason.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StringBool.call_once,
      read, UScalar.ofNatCore_val_eq, call, core.convert.IntoFrom.into,
      closing.alloc.string.String.Insts.CoreConvertFromShared0Str.from]
    split <;> split <;> first | rfl | omega

open session.printable.closure.Insts

private theorem character (c : Char) :
    CoreOpsFunctionFnMutTupleCharChar.call_mut () c = ok (clean c, ()) := by
  simp [CoreOpsFunctionFnMutTupleCharChar.call_mut, core.char.methods.Char.is_control, clean]
  split <;> split <;> first | rfl | omega

private theorem mapped (cs : List Char) :
    collectChars (closing.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      closing.core.iter.traits.iterator.IteratorChars CoreOpsFunctionFnMutTupleCharChar) ⟨cs, ()⟩ =
      ok (cs.map clean) := by
  induction cs with
  | nil =>
    rw [collectChars.eq_1]
    simp [closing.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      closing.core.iter.traits.iterator.IteratorChars]
  | cons c cs ih =>
    rw [collectChars.eq_1]
    simp [closing.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      closing.core.iter.traits.iterator.IteratorChars, CoreOpsFunctionFnMutTupleCharChar, character]
    erw [ih]
    simp

theorem cleaned (s : Str) :
    session.printable s = ok (printable (decodeStr s)) := by
  simp [session.printable, closing.core.str.Str.chars, core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.iterator.Iterator.collect.default,
    alloc.string.String.Insts.CoreIterTraitsCollectFromIteratorChar.from_iter,
    mapped, printable]

theorem search (xs : List Attachment) (p : proto.message.DetachParams) :
    ∃ found, xs.findM? (fun a => lookup a p) = ok found ∧
      found.map viewer = (xs.map viewer).find? (·.id == p.channel.val) := by
  induction xs with
  | nil => exact ⟨none, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨found, call, result⟩ := ih
    cases h : ((viewer x).id == p.channel.val)
    · refine ⟨found, ?_, ?_⟩
      · simpa [List.findM?, registryId, h] using call
      · simpa [h] using result
    · exact ⟨some x, by simp [List.findM?, registryId, h]; rfl, by simp [h]⟩

noncomputable def sendDetach (a : Attachment) (text : Option String) : Result (Option Attempt) := do
  let message ← text.mapM fun s => do
    let borrowed ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
    session.printable borrowed
  closing.detached a message

theorem detached (state : lifecycle.State) (sessions : Nat → Session)
    (p : proto.message.DetachParams) (fits : p.session.toByteArray.size ≤ Std.U32.max)
    (limit : Std.U64) (room : ∀ s ∈ p.reason, s.utf8ByteSize ≤ Std.U32.max)
    (code : proto.message.ErrorCode → V2.ErrorCode) :
    let key := toStr p.session fits
    let handle := (Life.slot (state.sessions key)).screen
    let result := detach limit.val (handle.map (viewers ∘ sessions)) p.channel.val p.reason
    (∃ msg, closing.reason p limit = ok (.Err (.LimitExceeded, msg)) ∧
      result = .error .limitExceeded) ∨
    (closing.reason p limit = ok (.Ok ()) ∧
      Life.lookup state key (get (Life.slot (state.sessions key))) ∧
      match handle with
      | none => result = .error .noSuchSession
      | some id =>
        ∃ found, (sessions id).attached.val.findM? (fun a => lookup a p) = ok found ∧
          match found with
          | none => missing = ok .NoSuchAttachment ∧ result = .error .noSuchAttachment
          | some a => ∃ out, sendDetach a p.reason = ok out ∧
            result = .ok (out.map fun x => ((x.1.val, x.2.1.val), notice code x.2.2)) ∧
            ∀ x ∈ out, x.1 = p.channel) := by
  intro key handle result
  rw [reasonLimit p limit (fun s h => by have := room s h; scalar_tac)]
  cases bound : p.reason.any (·.utf8ByteSize > limit.val)
  case true =>
    left
    simp [result, detach, bound]; rfl
  right
  refine ⟨rfl, Life.get state key, ?_⟩
  unfold result
  cases handle with
  | none => simp [detach, bound]; rfl
  | some id =>
    obtain ⟨found, call, matchId⟩ := search (sessions id).attached.val p
    refine ⟨found, call, ?_⟩
    simp only [Option.map_some, Function.comp_apply, viewers, detach, bound, ← matchId]
    cases found with
    | none => exact ⟨rfl, rfl⟩
    | some a =>
      have selected : a.id = p.channel := by
        have h := List.find?_some (p := fun v : Viewer => v.id == p.channel.val) matchId.symm
        simp [viewer] at h
        scalar_tac
      have message : (p.reason.mapM fun s => do
          let borrowed ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
          session.printable borrowed) = ok (p.reason.map printable) := by
        cases reason : p.reason with
        | none => rfl
        | some s =>
          obtain ⟨borrowed, read, same⟩ := Pages.deref s (room s (by simp [reason]))
          simp [Option.mapM, read, cleaned, same, mapOk]
      cases e : a.close <;>
        simp [sendDetach, message, closing.detached, closing.alloc.sync.Weak.upgrade, viewer,
          Viewer.route, e, notice, reasonOf, selected] <;> rfl

end AttachmentEnd

import V2.ShutdownGate
import Shutdown
import Pending
import PagesExample
import AttachmentEnd

open Aeneas Aeneas.Std Result V2.ShutdownGate

namespace ShutdownGateProof

theorem raw (c : gate.Connection) (r : Admission.Request) (b : Admission.bounded c r)
    (op : Call) (method : r.method = op.method.name) :
    c.admit r = ok (if Admission.authority c.access = .control then .Ok r
      else .Err (r.id, .ReadOnly)) := by
  rw [gate.Connection.admit, Admission.permits c r b.1 b.2.1 b.2.2, bind_ok]
  simp only [method, authority, decide_eq_true_eq]
  split <;> rfl

def closed := (ShutdownCheck.server true true).is_stopping

theorem observed : closed = ok true := by
  simp [closed, ShutdownCheck.server, shutdown.Registry.is_stopping, shutdown.Tracker.is_closed]

theorem tracking (r : shutdown.Registry) (h : r.launches.closed = true) :
    r.is_stopping = closed := by
  simp [observed, shutdown.Registry.is_stopping, shutdown.Tracker.is_closed, h]

theorem create (r : launch.Registry) (p : launch.proto.message.CreateParams) :
    ∃ code text, (do let stopping ← closed; launch.Registry.create {r with stopping} p) =
      ok (.Err (code,text)) ∧ LaunchCheck.code code = some (denied .create) := by
  simp [observed, launch.Registry.create, core.option.Option.take, launch.Registry.prepare,
    core.convert.IntoFrom.into, launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    Rendezvous.bytesRoundtrip, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, LaunchCheck.code, denied]

theorem run (r : launch.Registry) (p : launch.proto.message.RunParams)
    (size : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max) :
    ∃ code text, (do let stopping ← closed; launch.Registry.run {r with stopping} p) =
      ok (.Err (code,text)) ∧ LaunchCheck.code code = some (denied (.run r.config.log_dir.isSome)) := by
  cases h : r.config.log_dir with
  | none =>
    obtain ⟨msg, step⟩ := ShutdownCheck.runWithoutLog r p h
    exact ⟨_, msg, step, rfl⟩
  | some path =>
    simp [observed, launch.Registry.run, h, launch.core.option.Option.as_deref,
      LaunchCheck.deref path (size path (by simp [h])), core.option.Option.ok_or_else,
      launch.Registry.prepare, core.convert.IntoFrom.into,
      launch.alloc.string.String.Insts.CoreConvertFromShared0Str.from, Rendezvous.bytesRoundtrip,
      core.result.Result.Insts.CoreOpsTry.branch, LaunchCheck.code, denied,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem removal (state : lifecycle.State) (id : Str) (sessions : Nat → closing.Session) :
    (do let stopping ← closed; closing.gate stopping) =
        ok (.Err (.Internal, decodeStr (toStr "server stopping"))) ∧
    V2.AttachmentEnd.removeGuard true
      ((Life.slot (state.sessions id)).screen.map (AttachmentEnd.statusOf ∘ sessions)) =
        some (denied .remove) := by
  rw [observed, bind_ok]
  simpa only [ite_true, denied] using AttachmentEnd.gate true state id sessions

open entry pages in
theorem edit {T E : Type}
    (f : core.ops.function.FnOnce E Session ((T × Bool × Option entry.proto.message.Session) × Session)) (env : E)
    (r : Registry) (w : Writer) (key : String) :
    ∃ code text,
      (do let stopping ← closed; Registry.edit_metadata f {r with stopping} w key env) =
        ok (.Err (code, text), w) ∧ Publication.error code =
        denied (.ack (V2.Pages.inspect (Pages.rows r.state) key).isSome) := by
  obtain ⟨call, lookup⟩ := Pages.get {r with stopping := true} key
  simp only at lookup call
  rw [lookup]
  cases h : Pages.lookup r.state key <;>
    simp [observed, Registry.edit_metadata, call, h, Registry.is_stopping, internal, denied,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.IntoFrom.into,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Publication.error]

def labelCall (r : entry.pages.Registry) (p : entry.proto.message.LabelParams) : Call :=
  .label p.label.utf8ByteSize r.config.limits.label.val
    (V2.Pages.inspect (Pages.rows r.state) p.session).isSome

open entry pages in
theorem label (r : entry.pages.Registry)
    (p : entry.proto.message.LabelParams) (size : p.label.utf8ByteSize ≤ Std.Usize.max)
    (w : entry.pages.Writer) (id : Std.I64) :
    ∃ code text,
      (do let stopping ← closed; entry.pages.dispatch {r with stopping} w id (.Label p)) =
        ok (.Err (code, text), w) ∧ Publication.error code = denied (labelCall r p) := by
  obtain ⟨cap, call, eq⟩ := markerCap r.config.limits.label
  have cmp : cap.val < p.label.utf8ByteSize ↔ r.config.limits.label.val < p.label.utf8ByteSize := by omega
  have n : UScalar.inBounds .Usize p.label.utf8ByteSize := by scalar_tac
  obtain ⟨code, text, guarded, result⟩ := edit
    pages.label.closure.Insts.CoreOpsFunctionFnOnceTupleSessionPairTupleTupleBoolOptionSessionSession
    p.label r w p.session
  rw [observed, bind_ok] at guarded
  by_cases over : r.config.limits.label.val < p.label.utf8ByteSize
  · simp [observed, dispatch, pages.label, alloc.string.String.len, checkedMk n, call, cmp, over,
      core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Publication.error, labelCall, denied]
  refine ⟨code, text, ?_, ?_⟩
  · simp [observed, dispatch, pages.label, alloc.string.String.len, checkedMk n, call, cmp, over,
      guarded, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [result, labelCall]
    cases V2.Pages.inspect (Pages.rows r.state) p.session <;>
      simp [denied, over]

theorem prior (handle : gate.Handle) :
    ∃ state, handle.state = ok state ∧
      (state = .Open ↔ opening (some (Admission.handle handle)) = .channelInUse) ∧
      (state ≠ .Open ↔ opening (some (Admission.handle handle)) = .internal) := by
  refine ⟨_, Admission.state handle, ?_⟩
  cases h : handle.task <;> cases e : handle.ended <;> simp [opening, V2.Opening.slot, Admission.handle, h, e]

def labelRequest (c : gate.Connection) (r : Admission.Request) (registry : entry.pages.Registry)
    (p : entry.proto.message.LabelParams) (w : entry.pages.Writer) :
    Result (V2.Pending.Terminal × entry.pages.Writer) := do
  let admitted ← c.admit r
  match admitted with
  | .Err (id, code) => ok (.reject id.val (Admission.error code), w)
  | .Ok forwarded =>
    let stopping ← closed
    let (result, next) ← entry.pages.dispatch {registry with stopping} w forwarded.id (.Label p)
    match result with
    | .Ok _ => ok (.answer forwarded.id.val, next)
    | .Err (code, _) => ok (.reject forwarded.id.val (Publication.error code), next)

theorem guarded (c : gate.Connection) (r : Admission.Request) (b : Admission.bounded c r)
    (method : r.method = "label") (registry : entry.pages.Registry)
    (p : entry.proto.message.LabelParams) (size : p.label.utf8ByteSize ≤ Std.Usize.max)
    (w : entry.pages.Writer) :
    labelRequest c r registry p w =
      ok (request (Admission.authority c.access) (Admission.observed c) r.id.val
        (Admission.sessionField r.params) (labelCall registry p) true, w) := by
  rw [labelRequest, raw c r b (labelCall registry p) method, priority]
  by_cases allowed : Admission.authority c.access = .control
  · obtain ⟨code,text,call,eq⟩ := label registry p size w r.id
    rw [observed, bind_ok] at call
    simp [allowed, observed, call, eq]
  · simp [allowed, Admission.error]

def envelope (id : Std.I64) (p : entry.proto.message.LabelParams) : Admission.Request :=
  ⟨id, "label", Rendezvous.observe (.obj [("label", .str p.label), ("session", .str p.session)])⟩

theorem target (id : Std.I64) (p : entry.proto.message.LabelParams) :
    Admission.sessionField (envelope id p).params = some p.session := by
  change (Admission.project (envelope id p)).session = _
  rw [envelope, Rendezvous.requestHead]
  exact V2.Payload.survivingSession id.val "label" [("label", .str p.label)] p.session

theorem outstanding (c : gate.Connection) (registry : entry.pages.Registry)
    (requestId : Std.I64) (p : entry.proto.message.LabelParams)
    (b : Admission.bounded c (envelope requestId p)) (size : p.label.utf8ByteSize ≤ Std.Usize.max)
    (w : entry.pages.Writer) (pending : gate.PendingMap) (id : Std.I64) (token : Nat)
    (room : pending.serial.val < Std.U64.max) {T : Type} (value : T) :
    ∃ after,
      (do let started ← gate.wait_ticket pending id token token
          let deniedRequest ← labelRequest c (envelope requestId p) registry p w
          let completion ← gate.finish started.2 started.1.1 (.Ok value)
          ok (deniedRequest.1, deniedRequest.2, completion.1, Ticket.state completion.2)) =
      ok (request (Admission.authority c.access) (Admission.observed c) requestId.val
            (some p.session) (labelCall registry p) true, w,
          some (id, .Ok value), after) ∧
      after = V2.Pending.remove (V2.Pending.register (Ticket.state pending) id.val).2 id.val := by
  obtain ⟨claim, active, waitCall, _, _, ticket, _⟩ := Ticket.launch pending false id token room
  obtain ⟨answer, next, finished, eq, same, _⟩ := Ticket.finish active claim (.Ok value)
  rw [Ticket.outcome, (V2.ShutdownGate.pending _ _ _ _ ticket).1, Prod.mk.injEq] at eq
  refine ⟨Ticket.state next, ?_, eq.2⟩
  simp only [waitCall, bind_ok, guarded c _ b rfl registry p size w, target, finished]
  obtain ⟨events, _⟩ := eq
  rcases answer with _ | ⟨caller, reply⟩
  · contradiction
  obtain ⟨_,rfl⟩ := same caller reply rfl
  simp [Ticket.terminal] at events
  rw [IScalar.eq_of_val_eq events]
  rfl

namespace Example

open Pages.Example

def peer (registry : gate.Registry) (access : gate.Access) : gate.Connection :=
  ⟨registry, some Rendezvous.Example.peer, false, access, ⟨[]⟩⟩

def params : entry.proto.message.LabelParams := ⟨"a","é"⟩

theorem held (registry : gate.Registry) :
    ∃ pending after, gate.fresh = ok pending ∧
      labelRequest (peer registry (.Watch none)) (envelope 3#i64 params) sample params writer =
        ok (.reject 3 .readOnly, writer) ∧
      (do let started ← gate.wait_ticket pending 5#i64 7 7
          let result ← labelRequest (peer registry .Control) (envelope 3#i64 params) sample params writer
          let completion ← gate.finish started.2 started.1.1 (.Ok 9#u64)
          ok (result.1, result.2, completion.1, Ticket.state completion.2)) =
        ok (.reject 3 .internal, writer, some (5#i64, .Ok 9#u64), after) ∧ after.active 5 = none := by
  obtain ⟨pending, fresh, initial⟩ := Ticket.initial
  have room : pending.serial.val < Std.U64.max := by
    change (Ticket.state pending).serial < _
    rw [initial]
    change 0 < Std.U64.max
    scalar_tac
  have valid (a : gate.Access) (scope : (Admission.authority a).scope = none) :
      Admission.bounded (peer registry a) (envelope 3#i64 params) := by
    simp only [Admission.bounded, peer, scope, target]
    simp [Admission.small, params, envelope, U32.max_eq]
    decide +kernel
  have fits : params.label.utf8ByteSize ≤ Std.Usize.max := by change 2 ≤ Std.Usize.max; scalar_tac
  have watch := guarded _ _ (valid (.Watch none) rfl) rfl sample params fits writer
  obtain ⟨after, result, state⟩ := outstanding _ sample 3#i64 params (valid .Control rfl)
    fits writer pending 5#i64 7 room 9#u64
  refine ⟨pending, after, fresh, ?_, ?_, ?_⟩
  · rw [watch, priority]; rfl
  · rw [result, priority]; rfl
  · rw [state]
    rfl

end Example
end ShutdownGateProof

import V2.Channel
import V2.Input
import Conn
import Size

open Aeneas Aeneas.Std Result

namespace Receive
open gate

open Rendezvous (slot)

def step : Next → Option V2.Channel.Effect
  | .Drop => some .drop
  | .End ch code => some (.endAttempt ch.bv (Admission.error code))
  | .Error ch code => some (.error ch.bv (Admission.error code))
  | .Report s id v => some (.report id.val s.id (Sizing.report v))
  | .Queue id s bytes none => some (.queue id.val s.id (bytes.val.map fun b => UInt8.ofBitVec b.bv))
  | _ => none

theorem input (c : Connection) (ch : Std.U32) (payload : Slice Std.U8) :
    ∃ out, c.input ch payload = ok out ∧
      step out = some (V2.Channel.input ch.bv (slot c ch)
        (payload.val.map fun b => UInt8.ofBitVec b.bv)) := by
  obtain ⟨w, write, same⟩ := Admission.write c ch
  have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 payload = ok ⟨payload⟩ := by
    have h := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 payload (by intros; rfl)
    cases e : alloc.slice.Slice.to_vec core.clone.CloneU8 payload <;> simp_all
  unfold V2.Channel.input slot
  rw [← same, Connection.input.eq_def, write, bind_ok]
  cases w <;> simp [Connection.refuse_read_only, copy, step, Admission.writeTarget,
    Admission.error]
  rfl

abbrev Decoded := core.result.Result entry.proto.message.Viewport Unit

def decode : Decoded → Option V2.Size.Report
  | .Ok v => some (Sizing.report v)
  | .Err _ => none

def sizeAnswer : core.result.Result Unit (entry.proto.message.ErrorCode × String) →
    core.result.Result Unit (gate.proto.message.ErrorCode × String)
  | .Ok x => .Ok x
  | .Err (_, msg) => .Err (.InvalidRequest, msg)

def observedRunning (running : Bool) :
    core.result.Result Unit (gate.proto.message.ErrorCode × String) :=
  if running then .Ok () else .Err (.NotRunning, V2.Input.notRunning false)

def continueWith (second : Connection) (ch : Std.U32) (running : Bool) : Next → Result Next
  | .Check v => do
    let checked ← entry.size.check_size v.size
    second.after_size ch v (sizeAnswer checked) (observedRunning running)
  | next => ok next

def view (first second : Connection) (ch : Std.U32) (decoded : Decoded) (running : Bool) :=
  Aeneas.Std.bind (first.viewport ch decoded) (continueWith second ch running)

theorem firstCheck (first : Connection) (ch : Std.U32) (decoded : Decoded) :
    first.viewport ch decoded = ok (if V2.Channel.openNow (slot first ch) then
      match decoded with
      | .Err _ => .End ch .InvalidRequest
      | .Ok v => .Check v
    else .Drop) := by
  rw [Connection.viewport.eq_def, Admission.onChannel, bind_ok]
  unfold slot
  cases first.channels.entries.find? (fun e => e.1 == ch) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_, i, r, w, _, e, t⟩
    cases e <;> cases t <;> cases decoded <;> rfl

theorem viewport (first second : Connection) (ch : Std.U32) (decoded : Decoded) (running : Bool) :
    ∃ out, view first second ch decoded running = ok out ∧
      step out = some (V2.Channel.viewport ch.bv (slot first ch) (slot second ch)
        (decode decoded) running) := by
  rw [view, firstCheck, bind_ok, V2.Channel.viewport.eq_def]
  split
  · cases decoded with
    | Err _ => exact ⟨_, rfl, rfl⟩
    | Ok v =>
      rw [continueWith, Sizing.checkSize, bind_ok]
      obtain ⟨w, write, same⟩ := Admission.write second ch
      have actual : V2.Access.channelWrite (slot second ch) = Admission.writeTarget w := same.symm
      have dims : (Sizing.report v).dimensions = Sizing.dimensions v.size := rfl
      cases w <;> cases running <;> by_cases valid : V2.Size.valid (Sizing.dimensions v.size) <;>
        simp [actual, Connection.after_size, write, Sizing.validation, valid, sizeAnswer, dims,
          Admission.writeTarget, step, observedRunning, decode, Connection.refuse_read_only, Admission.error]
  · exact ⟨_, rfl, rfl⟩

def effects (first second : Connection) (decodeBytes : Slice Std.U8 → Decoded)
    (running : Bool) : Rendezvous.Routed → Result (Option V2.Channel.Effect)
  | .Ok (.Input ch body) => step <$> first.input ch body
  | .Ok (.Viewport ch body) => step <$> view first second ch (decodeBytes body) running
  | _ => ok none

def expected (first second : Connection) (decodeBytes : Slice Std.U8 → Decoded)
    (running : Bool) (body : Slice Std.U8) : V2.Connection.Route → Option V2.Channel.Effect
  | .attach .input ch =>
    some (V2.Channel.input ch (slot first ⟨ch⟩) (body.val.map fun b => UInt8.ofBitVec b.bv))
  | .attach .viewport ch =>
    some (V2.Channel.viewport ch (slot first ⟨ch⟩) (slot second ⟨ch⟩) (decode (decodeBytes body)) running)
  | _ => none

theorem parsed (first second : Connection) (decodeBytes : Slice Std.U8 → Decoded)
    (running : Bool) (bytes : Slice Std.U8) :
    let limits := first.registry.config.limits
    ∃ frame, _root_.proto.frame.parse_frame bytes limits.max_frame = ok frame ∧
      _root_.view frameView frame = V2.parseFrame (bytes.val.map U8.bv) limits.max_frame.val ∧
      ∀ h body, frame = .Ok (h, body) →
        ∃ g out, Rendezvous.header g = headerView h ∧ first.route g body = ok out ∧
          effects first second decodeBytes running out =
            ok (expected first second decodeBytes running body
              (V2.Connection.route (Rendezvous.stage first) (headerView h) limits.control_body.val)) := by
  obtain ⟨frame, bare, meaning, routed⟩ := Rendezvous.parsedRoute first bytes
  refine ⟨frame, bare, meaning, ?_⟩
  intro h body accepted
  obtain ⟨g, out, same, route, forwarded, policy⟩ := routed h body accepted
  refine ⟨g, out, same, route, ?_⟩
  rw [← policy]
  cases out with
  | Err _ => rfl
  | Ok a =>
    cases a <;> try rfl
    · rename_i ch payload
      have eq : payload = body := forwarded
      subst payload
      obtain ⟨next, entered, effect⟩ := input first ch body
      simp [effects, entered, map_eq_bind_pure_comp, effect]
      rfl
    · rename_i ch payload
      have eq : payload = body := forwarded
      subst payload
      obtain ⟨next, entered, effect⟩ := viewport first second ch (decodeBytes body) running
      simp [effects, entered, map_eq_bind_pure_comp, effect]
      rfl

theorem fallback (recheck : Connection) (ch : Std.U32) (code : gate.proto.message.ErrorCode)
    (sending : core.result.Result Unit Unit) :
    recheck.end ch code sending =
      ok (if V2.Channel.direct (slot recheck ch) (match sending with | .Ok _ => true | .Err _ => false)
        then some (ch, code) else none) := by
  rw [Connection.end.eq_def, Admission.onChannel, bind_ok]
  unfold slot
  cases recheck.channels.entries.find? (fun e => e.1 == ch) with
  | none => simp [core.option.Option.is_some_and, V2.Channel.direct, V2.Channel.openNow, V2.Connection.live]
  | some pair =>
    rcases pair with ⟨_, i, r, w, _, e, t⟩
    cases e <;> cases t <;> cases sending <;>
      simp [Option.filter, core.option.Option.is_some_and, Admission.handle, V2.Channel.direct,
        V2.Channel.openNow, V2.Connection.live, core.result.Result.is_ok,
        Connection.end.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HandleBool.call_once]

theorem report (first second : Connection) (ch : Std.U32) (decoded : Decoded) (running : Bool)
    (session : gate.Session) (id : Std.U64) (v : entry.proto.message.Viewport)
    (called : view first second ch decoded running = ok (.Report session id v)) :
    V2.Channel.openNow (slot first ch) = true ∧ decoded = .Ok v ∧
    V2.Size.valid (Sizing.report v).dimensions ∧
    V2.Access.channelWrite (slot second ch) = .writable id.val session.id ∧ running = true := by
  obtain ⟨out, received, equal⟩ := viewport first second ch decoded running
  rw [called, ok.injEq] at received
  subst out
  obtain ⟨openNow, observed, valid, authority, ready⟩ :=
    (V2.Channel.reportsOnlyWhenLive _ _ _ _ _ id.val session.id (Sizing.report v)).mp
      (Option.some.inj equal.symm)
  refine ⟨openNow, ?_, valid, authority, ready⟩
  cases decoded with
  | Err _ => cases observed
  | Ok u =>
    have same : Sizing.report u = Sizing.report v := Option.some.inj observed
    rw [← same] at valid
    have dims : V2.Size.valid (Sizing.dimensions u.size) := valid
    obtain ⟨w, write, _⟩ := Admission.write second ch
    rw [view, firstCheck, openNow, ready] at called
    cases w <;> simp [continueWith, Sizing.checkSize, Sizing.validation, dims, Connection.after_size,
      write, sizeAnswer, observedRunning, Connection.refuse_read_only] at called
    rw [called.2.2]

open Rendezvous

private theorem payloadEq (x y : Slice Std.U8) (same : x.val.map U8.bv = y.val.map U8.bv) : x = y := by
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)) same

def dataFrame (viewport : Bool) (ch : Std.U32) (len : Std.U32) : V2.Header :=
  ⟨if viewport then .viewport else .input, ch.bv, len.bv⟩

def channelAction (viewport : Bool) (ch : Std.U32) (payload : Slice Std.U8) : gate.Action :=
  if viewport then .Viewport ch payload else .Input ch payload

theorem encoded (c : gate.Connection) (hasPeer : c.hello.isSome) (viewport : Bool)
    (ch len : Std.U32) (nonzero : ch.bv ≠ 0#32) (bytes payload : Slice Std.U8)
    (same : bytes.val.map U8.bv = V2.encodeHeader (dataFrame viewport ch len) ++ payload.val.map U8.bv)
    (size : len.val = payload.val.length) (bound : len.val ≤ c.registry.config.limits.max_frame.val)
    (control : viewport → len.val ≤ c.registry.config.limits.control_body.val) :
    ∃ h g, _root_.proto.frame.parse_frame bytes c.registry.config.limits.max_frame = ok (.Ok (h, payload)) ∧
      headerView h = dataFrame viewport ch len ∧ header g = headerView h ∧
      c.route g payload = ok (.Ok (channelAction viewport ch payload)) := by
  obtain ⟨frame, parsed, meaning, delivered⟩ := parsedRoute c bytes
  rw [same, V2.frameRoundTrip _ _ _ bound (by rw [List.length_map]; exact size)] at meaning
  rcases frame with (⟨h, actual⟩ | rejected)
  · obtain ⟨headerEq, dataEq⟩ := Prod.mk.inj (Except.ok.inj meaning)
    have samePayload := payloadEq actual payload dataEq
    change headerView h = _ at headerEq
    subst actual
    obtain ⟨g, out, converted, got, passed, expected⟩ := delivered h payload rfl
    have routed : V2.Connection.route (stage c) (dataFrame viewport ch len)
          c.registry.config.limits.control_body.val =
        .attach (if viewport then .viewport else .input) ch.bv := by
      obtain ⟨peer, observed⟩ := Option.isSome_iff_exists.mp hasPeer
      cases viewport <;>
        simp [stage, observed, dataFrame, V2.Connection.route, V2.FrameKind.allowedOn,
          V2.FrameKind.direction, V2.FrameKind.channelKind, V2.FrameKind.payloadKind,
          nonzero, show len.bv.toNat = len.val from rfl] at control ⊢
      exact control
    rw [headerEq, routed] at expected
    refine ⟨h, g, parsed, headerEq, converted, ?_⟩
    rw [got]
    rcases out with (a|_) <;> try contradiction
    cases a <;> cases viewport <;> simp [dispatch, Rendezvous.forwarded, channelAction] at expected passed ⊢
    all_goals subst_vars; exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat expected), rfl⟩
  · contradiction

end Receive

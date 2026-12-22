import Access
import V2.ControlJson
import Constants
import Decoder
import Proof

open Aeneas Aeneas.Std Result

namespace Rendezvous
open gate
open V2.Connection

theorem bytesRoundtrip (s : String) (bound : s.toByteArray.size ≤ Std.U32.max) :
    gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s bound) = ok s := by
  unfold gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  conv => rhs; rw [← String.fromUTF8Lossy_toByteArray (s := s)]
  congr 2
  simp only [toStr, RustString.bytes, Slice.val, Slice.from,
    Data.ListN.ListN.from_to_inverse, List.map_map, Function.comp_def]
  change ByteArray.mk ((List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _).toArray) = _
  simp

def limits (l : gate.proto.limits.Limits) : V2.Limits :=
  ⟨l.max_frame.val, l.control_body.val, l.ring.val, l.input_queue.val, l.scrollback.val,
    l.continuation.val, l.label.val, l.text.val, l.markers.val, l.records.val, l.commands.val,
    l.page.val, l.hello_timeout.val, l.remove_grace.val, l.events.val, l.attachments.val⟩

def server (l : gate.Connection) (engine : String) : Server :=
  ⟨l.registry.config.version, engine, l.registry.incarnation, limits l.registry.config.limits⟩

def hello (h : gate.proto.message.Hello) : Hello :=
  ⟨⟨h.client.name, h.client.version⟩, h.engine, h.capabilities.val⟩

def project (w : gate.proto.message.Welcome) : Welcome :=
  ⟨w.version.val, ⟨w.server.name, w.server.version⟩, w.engine, w.incarnation, w.capabilities.val,
    limits w.limits⟩

def stage (l : gate.Connection) : Stage :=
  match l.hello with
  | none => .awaiting
  | some h => .established (hello h)

theorem initial (a : gate.Access) (r : Registry) :
    ∃ l, gate.Connection.start a r = ok l ∧ stage l = .awaiting ∧ l.access = a ∧
      l.registry = r ∧ l.subscribed = false ∧ l.channels.entries = [] := by
  simp [Connection.start, std.collections.hash.map.HashMapKVRandomStateGlobal.new, stage]

private theorem checkVersion (v : Option Std.U64) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      v (some (core.convert.num.FromU64U32.from gate.proto.VERSION)) =
        ok (decide (v.map (·.val) ≠ some V2.protocolVersion)) := by
  cases v with
  | none => simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some i =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, gate.proto.VERSION, V2.protocolVersion,
      core.convert.num.FromU64U32.from]
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem locked (a : gate.Access)
    (bs : Admission.small (Admission.authority a).scope) :
    ∃ s, a.session = ok s ∧ s.isSome = (Admission.authority a).scope.isSome := by
  cases a
  · exact ⟨none, rfl, rfl⟩
  all_goals
    rename_i scope
    cases scope
    · exact ⟨none, rfl, rfl⟩
    case some s =>
      have bound : s.toByteArray.size ≤ Std.U32.max := bs s (by simp [Admission.authority, V2.Authority.scope])
      exact ⟨some (toStr s bound), by simp only [Access.session, core.option.Option.as_deref,
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, dite_eq_left bound, bind_ok], rfl⟩

abbrev Decoded := core.result.Result gate.proto.message.Hello Unit
abbrev Reply := core.result.Result
  (gate.proto.frame.FrameType × Std.U32 × gate.proto.message.Welcome) gate.proto.message.ErrorCode

def decode : Decoded → Option Hello
  | .Ok h => some (hello h)
  | .Err _ => none

def reply : Reply → Option gate.proto.message.Hello → Except V2.ErrorCode (Hello × Welcome)
  | .Err code, _ => .error (Admission.error code)
  | .Ok (_, _, w), some h => .ok (hello h, project w)
  | .Ok _, none => .error .internal

open serde_json.value

def member : V2.Json → Value
  | .str s => .text s
  | .int i => .integer i
  | _ => .other

def observe : V2.Json → Value
  | .obj fields => .object fun k =>
    let key := String.fromUTF8Lossy ⟨((Slice.val k).map (fun b => UInt8.ofNat b.val)).toArray⟩
    (fields.reverse.lookup key).map member
  | j => member j

def rawInput : Option V2.Json → core.result.Result Value Unit
  | none => .Err ()
  | some j => .Ok (observe j)

def parseU64 (j : V2.Json) : Option Std.U64 :=
  j.u64?.map (fun x => ⟨BitVec.ofNat 64 x⟩)

def parseI64 (j : V2.Json) : Option Std.I64 :=
  j.i64?.map (fun x => ⟨BitVec.ofInt 64 x⟩)

theorem unsigned (j : V2.Json) :
    Value.as_u64 (member j) = ok (parseU64 j) ∧ (parseU64 j).map (·.val) = j.u64? := by
  cases j <;> try exact ⟨rfl, rfl⟩
  rename_i i
  simp only [parseU64, V2.Json.u64?, member, Value.as_u64]
  split <;> refine ⟨rfl, ?_⟩
  · change some (BitVec.ofNat 64 i.toNat).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rfl

theorem signed (j : V2.Json) :
    Value.as_i64 (member j) = ok (parseI64 j) ∧ (parseI64 j).map (·.val) = j.i64? := by
  cases j <;> try exact ⟨rfl, rfl⟩
  rename_i i
  simp only [parseI64, V2.Json.i64?, member, Value.as_i64]
  split <;> refine ⟨rfl, ?_⟩
  · rename_i range
    change some (BitVec.ofInt 64 i).toInt = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) range.1 range.2]
  · rfl

private theorem field (j : V2.Json) (key : String) (h : key.toByteArray.size ≤ Std.U32.max) :
    Value.get (Shared0T.Insts.Serde_jsonValueIndexIndex Str.Insts.Serde_jsonValueIndexIndex)
      (observe j) (toStr key h) = ok ((j.field? key).map member) := by
  have eq := bytesRoundtrip key h
  unfold gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from at eq
  simp only [ok.injEq] at eq
  cases j <;> try rfl
  simp [Value.get, Shared0T.Insts.Serde_jsonValueIndexIndex.index_into,
    Str.Insts.Serde_jsonValueIndexIndex.index_into, observe, V2.Json.field?, eq]

theorem versionRead (j : V2.Json) :
    ∃ n, (do
      let field ← Value.get (Shared0T.Insts.Serde_jsonValueIndexIndex Str.Insts.Serde_jsonValueIndexIndex)
        (observe j) (toStr "version")
      core.option.Option.and_then
        gate.Connection.hello.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ValueOptionU64 field ()) = ok n ∧
      n.map (·.val) = ((j.field? "version").bind V2.Json.u64?) := by
  rw [field, bind_ok]
  cases j.field? "version" with
  | none => exact ⟨_, rfl, rfl⟩
  | some t => exact ⟨_, (unsigned t).1, (unsigned t).2⟩

theorem idRead (raw : Option V2.Json) :
    ∃ n, (do
      let obj ← core.result.Result.ok (rawInput raw)
      core.option.Option.and_then
        Connection.envelope.closure.Insts.CoreOpsFunctionFnOnceTupleValueOptionI64 obj ()) = ok n ∧
      n.map (·.val) = (raw.bind (·.field? "id")).bind V2.Json.i64? := by
  cases raw with
  | none => exact ⟨none, by simp [rawInput, core.result.Result.ok, core.option.Option.and_then], rfl⟩
  | some j =>
    simp only [rawInput, core.result.Result.ok, bind_ok, core.option.Option.and_then,
      Connection.envelope.closure.Insts.CoreOpsFunctionFnOnceTupleValueOptionI64.call_once,
      field, Option.bind_some]
    cases j.field? "id" with
    | none => exact ⟨none, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual], rfl⟩
    | some t => exact ⟨_, by simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, (signed t).1], (signed t).2⟩

theorem outcome (l : gate.Connection) (raw : Option V2.Json) (d : Decoded)
    (engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (bs : Admission.small (Admission.authority l.access).scope) :
    ∃ resp next, gate.Connection.impl.hello l (rawInput raw) d (toStr engine bound) = ok (resp, next) ∧
      reply resp next.hello = handshake (Admission.authority l.access) (server l engine) raw (decode d) ∧
      match (resp : Reply) with
      | .Err _ => l = next
      | .Ok (k, ch, _) => k = .Welcome ∧ ch = 0#u32 ∧
        ∃ h, d = .Ok h ∧ next = {l with hello := some h} := by
  obtain ⟨s, scope, hs⟩ := locked l.access bs
  cases raw with
  | none => exact ⟨_, _, rfl, rfl, rfl⟩
  | some j =>
    cases j <;> try (simp only [gate.Connection.impl.hello, rawInput, observe, member, Value.is_object, bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl, rfl, rfl⟩)
    rename_i fields
    obtain ⟨v, actual, version⟩ := versionRead (.obj fields)
    simp only [gate.Connection.impl.hello, rawInput]
    have obj : (observe (.obj fields)).is_object = ok true := by rfl
    simp only [obj, bind_ok, ↓reduceIte]
    rw [← Aeneas.Std.bind_assoc, actual, bind_ok]
    simp only [lift, bind_ok, checkVersion, decide_eq_true_eq, version,
      core.convert.IntoFrom.into, gate.proto.message.ACTIVE_SIZE, bytesRoundtrip, alloc.string.String.Insts.CoreCloneClone.clone,
      scope, core.option.Option.is_some, hs]
    split
    · rename_i bad
      rw [versionFirst _ _ fields _ bad]
      exact ⟨_, _, rfl, rfl, rfl⟩
    rename_i good
    have vOk := not_not.mp good
    cases d with
    | Err _ =>
      refine ⟨_, _, rfl, ?_, rfl⟩
      simp [handshake, decode, vOk]
      rfl
    | Ok h =>
      rw [decode, accepted _ _ fields _ vOk]
      simp only
      split
      · rename_i scopedAccess
        refine ⟨_, _, rfl, ?_, ?_⟩
        · simp [reply, project, welcome, server, scopedAccess, gate.proto.VERSION, V2.protocolVersion]; rfl
        · exact ⟨rfl, rfl, h, rfl, rfl⟩
      · rename_i simple
        refine ⟨_, _, rfl, ?_, ?_⟩
        · simp [reply, project, welcome, server, simple, gate.proto.VERSION, V2.protocolVersion]; rfl
        · exact ⟨rfl, rfl, h, rfl, rfl⟩

def requestResult :
    core.result.Result Admission.Outcome gate.proto.message.ErrorCode → Except V2.ErrorCode V2.Access.Decision
  | .Ok r => .ok (Admission.decision r)
  | .Err e => .error (Admission.error e)

abbrev Requests := core.result.Result Admission.Request Unit

def decodedRequest : Requests → Option V2.Access.RequestHead
  | .Ok r => some (Admission.project r)
  | .Err _ => none

theorem envelope (c : gate.Connection) (raw : Option V2.Json)
    (typed : core.result.Result Admission.Request Unit)
    (b : ∀ r, typed = .Ok r → Admission.bounded c r) :
    ∃ out, c.envelope typed (rawInput raw) = ok out ∧
      (∀ r, out = .Ok (.Ok r) → typed = .Ok r) ∧ requestResult out =
      onRequest (Admission.authority c.access) (Admission.observed c) raw
        (decodedRequest typed) := by
  cases typed with
  | Ok r =>
    obtain ⟨out, body, forwarded, result⟩ := Admission.admit c r (b r rfl)
    refine ⟨.Ok out, ?_, ?_, ?_⟩
    · simp [Connection.envelope, body]
    · intro next same
      injection same with eq
      rw [forwarded next eq]
    · simp [requestResult, result, onRequest, decodedRequest]
  | Err e =>
    obtain ⟨id, actual, ids⟩ := idRead raw
    simp only [Connection.envelope]
    rw [← Aeneas.Std.bind_assoc, actual, bind_ok]
    cases id <;>
      simp only [onRequest, Option.bind_eq_bind, decodedRequest, ← ids] <;>
      exact ⟨_, rfl, by simp, rfl⟩

private theorem bodyCap (i : Std.U64) :
    ∃ j, gate.proto.limits.cap i = ok j ∧ j.val = V2.cap i.val Std.Usize.max := capV2 i

abbrev TypeId := gate.proto.frame.FrameType

def inWire : TypeId → _root_.proto.frame.FrameType
  | .Hello => .Hello
  | .Request => .Request
  | .Open => .Open
  | .Input => .Input
  | .Viewport => .Viewport
  | .Close => .Close
  | .Welcome => .Welcome
  | .Reply => .Reply
  | .Event => .Event
  | .Error => .Error
  | .Attached => .Attached
  | .Snapshot => .Snapshot
  | .SnapshotReady => .SnapshotReady
  | .SnapshotEnd => .SnapshotEnd
  | .Output => .Output
  | .Resized => .Resized
  | .Exited => .Exited
  | .Gap => .Gap
  | .Closed => .Closed

theorem gateFields (k : TypeId) (c : Std.U32) :
    (gate.proto.frame.FrameType.read_discriminant k).bv = (kind (inWire k)).tag ∧
    k.is_server = ok ((kind (inWire k)).direction == .server) ∧
    k.allowed_on c = ok ((kind (inWire k)).allowedOn c.bv) ∧
    k.is_json = ok ((kind (inWire k)).payloadKind == .json) := by
  rw [← (frameChannel _ _).2, ← (frameEncoding _).2]
  cases k <;> simp [inWire, V2.FrameKind.tag, V2.FrameKind.direction, gate.proto.frame.FrameType.is_server, lift,
    gate.proto.frame.FrameType.read_discriminant,
    gate.proto.frame.FrameType.is_json, _root_.proto.frame.FrameType.is_json,
    gate.proto.frame.FrameType.payload, _root_.proto.frame.FrameType.payload,
    gate.proto.frame.Payload.Insts.CoreCmpPartialEqPayload.eq, _root_.proto.frame.Payload.Insts.CoreCmpPartialEqPayload.eq,
    gate.proto.frame.Payload.read_discriminant, _root_.proto.frame.Payload.read_discriminant,
    gate.proto.frame.FrameType.allowed_on, _root_.proto.frame.FrameType.allowed_on,
    gate.proto.frame.FrameType.channel_kind, _root_.proto.frame.FrameType.channel_kind] <;> decide +kernel

def header (h : gate.proto.frame.Header) : V2.Header :=
  ⟨kind (inWire h.frame_type), h.channel.bv, h.length.bv⟩

abbrev Routed := core.result.Result Action gate.proto.message.ErrorCode

def dispatch : Routed → Route
  | .Err code => .fatal (Admission.error code)
  | .Ok (.Hello _) => .hello
  | .Ok (.Request _) => .request
  | .Ok (.Open c _) => .attach .open c.bv
  | .Ok (.Input c _) => .attach .input c.bv
  | .Ok (.Viewport c _) => .attach .viewport c.bv
  | .Ok (.Close c) => .attach .close c.bv
  | .Ok .Drop => .drop

def forwarded (bytes : Slice Std.U8) : Routed → Prop
  | .Ok (.Hello b) | .Ok (.Request b) | .Ok (.Open _ b) | .Ok (.Input _ b) | .Ok (.Viewport _ b) =>
    b = bytes
  | _ => True

def slot (c : gate.Connection) (ch : Std.U32) : Channel :=
  (c.channels.entries.find? fun e => e.1 == ch).map
    fun e => (e.2.id.val, Admission.handle e.2)

theorem close (c : gate.Connection) (ch : Std.U32) :
    ∃ id, c.drop_close ch = ok id ∧ id.map (·.val) = live (slot c ch) := by
  rw [Connection.drop_close, Connection.close_target, Admission.onChannel, bind_ok]
  unfold slot
  cases c.channels.entries.find? (fun e => e.1 == ch) with
  | none => exact ⟨none, by simp, rfl⟩
  | some pair =>
    rcases pair with ⟨_, i, r, w, _, e, t⟩
    cases t <;> cases e <;> simp [Option.filter, live, Admission.handle]

theorem receive (l : gate.Connection) (h : gate.proto.frame.Header) (body : Slice Std.U8)
    (size : (Slice.len body).val = h.length.val) :
    ∃ out, l.route h body = ok out ∧
      forwarded body out ∧ dispatch out = route (stage l) (header h) l.registry.config.limits.control_body.val := by
  obtain ⟨max, cap, value⟩ := bodyCap l.registry.config.limits.control_body
  obtain ⟨_, direction, channel, payload⟩ := gateFields h.frame_type h.channel
  have over : Slice.len body > max ↔ h.length.bv.toNat > l.registry.config.limits.control_body.val := by
    have bound : (Slice.len body).val ≤ Std.Usize.max := by scalar_tac
    change (Slice.len body).val > max.val ↔ h.length.val > _
    rw [value, V2.cap]
    omega
  simp only [gate.Connection.route, direction, channel, payload, cap, over, bind_ok, header, route, beq_iff_eq]
  rcases h with ⟨k, ch, len⟩
  cases k <;> cases seen : l.hello <;>
    simp [inWire, kind, V2.FrameKind.direction, V2.FrameKind.payloadKind, stage, seen,
      gate.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
      gate.proto.frame.FrameType.read_discriminant, core.option.Option.is_none,
      core.option.Option.is_some, dispatch, forwarded, Admission.error] <;>
    split <;> simp [*] <;> split <;> simp [*]

theorem sameFrame (h : _root_.proto.frame.Header) :
    ∃ g : gate.proto.frame.Header,
      inWire g.frame_type = h.frame_type ∧ g.channel = h.channel ∧ g.length = h.length ∧
        header g = headerView h := by
  rcases h with ⟨k, ch, len⟩
  cases k
  · exact ⟨⟨.Hello, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Request, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Open, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Input, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Viewport, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Close, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Welcome, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Reply, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Event, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Error, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Attached, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Snapshot, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.SnapshotReady, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.SnapshotEnd, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Output, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Resized, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Exited, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Gap, ch, len⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.Closed, ch, len⟩, rfl, rfl, rfl, rfl⟩

private theorem completeLength (bytes : V2.WireBytes) (max : Nat) (h : V2.Header)
    (body : V2.WireBytes) (parsed : V2.parseFrame bytes max = .ok (h, body)) :
    h.length.toNat = body.length := by
  unfold V2.parseFrame at parsed
  cases e : V2.parseHeader bytes max <;>
    simp only [e, Bind.bind, Except.bind] at parsed
  · contradiction
  split at parsed
  · cases parsed; assumption
  · contradiction

theorem parsedRoute (l : gate.Connection) (bytes : Slice Std.U8) :
    ∃ frame, _root_.proto.frame.parse_frame bytes l.registry.config.limits.max_frame = ok frame ∧
      view frameView frame = V2.parseFrame (bytes.val.map U8.bv) l.registry.config.limits.max_frame.val ∧
      ∀ h body, frame = .Ok (h, body) →
        ∃ g out, header g = headerView h ∧ l.route g body = ok out ∧
          forwarded body out ∧ dispatch out =
            route (stage l) (headerView h) l.registry.config.limits.control_body.val := by
  obtain ⟨frame, rust, spec⟩ := parseFrameV2 bytes l.registry.config.limits.max_frame
  refine ⟨frame, rust, spec, ?_⟩
  intro h body accepted
  subst frame
  obtain ⟨g, _, _, _, converted⟩ := sameFrame h
  have size := completeLength _ _ (headerView h) (body.val.map U8.bv) spec.symm
  rw [← converted, List.length_map] at size
  obtain ⟨out, result, eq⟩ := receive l g body (by simpa [Slice.len, header] using size.symm)
  exact ⟨g, out, converted, result, converted ▸ eq⟩

theorem decodedRoute (l : gate.Connection) (d : _root_.proto.frame.FrameDecoder)
    (a : Std.Array Std.U8 10#usize) (xs : List Std.U8) (ready : Buffered d (a.val ++ xs)) :
    let max := l.registry.config.limits.max_frame
    match V2.parseHeader ((a.val ++ xs).map U8.bv) max.val with
    | .error e => ∃ err, d.next_frame max = ok (.Err err, d) ∧ errorView err = e
    | .ok parsed =>
      UScalar.inBounds .Usize (d.pos.val + 10 + parsed.length.toNat) →
      if xs.length < parsed.length.toNat then Waiting d max (a.val ++ xs)
      else ∃ h bytes next g out,
        d.next_frame max = ok (.Ok (some (h, bytes)), next) ∧ headerView h = parsed ∧
        bytes.val = xs.take parsed.length.toNat ∧ Buffered next (xs.drop parsed.length.toNat) ∧
        header g = parsed ∧ l.route g bytes.slice = ok out ∧ forwarded bytes.slice out ∧
        dispatch out = route (stage l) parsed l.registry.config.limits.control_body.val := by
  intro max
  rw [List.map_append, ← headerMeaning]
  cases result : expectedHeader a max with
  | Err e => exact ⟨e, headerError a xs ready max result, rfl⟩
  | Ok h =>
    intro room
    have step := nextBody a xs ready max result room
    have length : (headerView h).length.toNat = h.length.val := rfl
    simp only [length]
    split at step
    · rename_i short
      rw [ite_eq_left short]; exact step
    · rename_i enough
      obtain ⟨bytes, next, decoded, payload, _, _, tail⟩ := step
      obtain ⟨g, _, _, _, converted⟩ := sameFrame h
      have len : (Slice.len bytes.slice).val = g.length.val := by
        have n := congrArg (fun v : V2.Header => v.length.toNat) converted
        change g.length.val = h.length.val at n
        change bytes.val.length = _
        rw [payload, List.length_take, min_eq_left (Nat.le_of_not_gt enough), n]
      obtain ⟨out, routed, forwarded⟩ := receive l g bytes.slice len
      rw [ite_eq_right enough]
      exact ⟨h, bytes, next, g, out, decoded, rfl, payload, tail, converted, routed, converted ▸ forwarded⟩

private theorem asHello (bytes : Slice Std.U8) (out : Routed) (b : forwarded bytes out)
    (h : dispatch out = .hello) : out = .Ok (.Hello bytes) := by
  cases out with
  | Err _ => contradiction
  | Ok a =>
    cases a <;> try contradiction
    simp only [forwarded] at b
    rw [b]

private theorem asRequest (bytes : Slice Std.U8) (out : Routed) (b : forwarded bytes out)
    (h : dispatch out = .request) : out = .Ok (.Request bytes) := by
  cases out with
  | Err _ => contradiction
  | Ok a =>
    cases a <;> try contradiction
    simp only [forwarded] at b
    rw [b]


theorem handshakeThenRequest (c : gate.Connection) (bytes : Slice Std.U8)
    (awaiting : stage c = .awaiting)
    (engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (bs : Admission.small (Admission.authority c.access).scope)
    (raw : Slice Std.U8 → Option V2.Json) (peer : Slice Std.U8 → Decoded)
    (req : Slice Std.U8 → Requests) :
    let limit := c.registry.config.limits
    ∃ first, _root_.proto.frame.parse_frame bytes limit.max_frame = ok first ∧
    view frameView first = V2.parseFrame (bytes.val.map U8.bv) limit.max_frame.val ∧
    ∀ h body, first = .Ok (h, body) →
    route .awaiting (headerView h) limit.control_body.val = .hello →
    ∃ g resp next, header g = headerView h ∧ c.route g body = ok (.Ok (.Hello body)) ∧
      gate.Connection.impl.hello c (rawInput (raw body)) (peer body) (toStr engine bound) = ok (resp, next) ∧
      reply resp next.hello =
        handshake (Admission.authority c.access) (server c engine) (raw body) (decode (peer body)) ∧
      (∀ code, resp = .Err code → next = c) ∧
      ∀ k ch w, resp = .Ok (k, ch, w) → k = .Welcome ∧ ch = 0#u32 ∧
        (∃ hello, peer body = .Ok hello ∧ next = { c with hello := some hello }) ∧
        ∀ followed, ∃ second, _root_.proto.frame.parse_frame followed limit.max_frame = ok second ∧
          view frameView second = V2.parseFrame (followed.val.map U8.bv) limit.max_frame.val ∧
          ∀ h' payload, second = .Ok (h', payload) →
          ∃ g' out, header g' = headerView h' ∧ next.route g' payload = ok out ∧
            dispatch out = route (stage next) (headerView h') limit.control_body.val ∧
            dispatch out ≠ .hello ∧
            (dispatch out = .request → (∀ r, req payload = .Ok r → Admission.bounded c r) →
              out = .Ok (.Request payload) ∧
              ∃ result, next.envelope (req payload) (rawInput (raw payload)) = ok result ∧
                (∀ r, result = .Ok (.Ok r) → req payload = .Ok r) ∧
                requestResult result = onRequest (Admission.authority c.access)
                  (Admission.observed c) (raw payload) (decodedRequest (req payload))) := by
  intro limit
  obtain ⟨first, parse, view, follow⟩ := parsedRoute c bytes
  refine ⟨first, parse, view, ?_⟩
  intro h body success openGate
  obtain ⟨g, out, headerOK, routeOK, sent, action⟩ := follow h body success
  rw [awaiting, openGate] at action
  rw [asHello body out sent action] at routeOK
  obtain ⟨resp, next, result, matched, state⟩ := outcome c (raw body) (peer body) engine bound bs
  refine ⟨g, resp, next, headerOK, routeOK, result, matched, ?_, ?_⟩
  · intro code stop
    subst resp
    exact Eq.symm state
  intro k ch w accepted
  subst resp
  obtain ⟨kind, channel, hello, peerOK, rfl⟩ := state
  refine ⟨kind, channel, ⟨hello, peerOK, rfl⟩, ?_⟩
  intro followed
  let next := {c with hello := some hello}
  obtain ⟨second, parse', view', follow'⟩ := parsedRoute next followed
  refine ⟨second, parse', view', ?_⟩
  intro h' payload success'
  obtain ⟨g', out', headerOK', routeOK', sent', action'⟩ := follow' h' payload success'
  refine ⟨g', out', headerOK', routeOK', action', ?_, ?_⟩
  · rw [action']
    simp [route, stage, next]
    split
    · simp
    cases (headerView h').kind <;> simp
  · intro request bounded
    exact ⟨asRequest payload out' sent' request, envelope next (raw payload) (req payload) bounded⟩

theorem requestHead (id : Std.I64) (method : String) (params : V2.Json) :
    Admission.project ⟨id, method, observe params⟩ =
      V2.Payload.requestHead id.val method params := by
  suffices Admission.sessionField (observe params) =
      (params.collapse.member? "session").bind V2.Json.string? by
    rw [Admission.project, V2.Payload.requestHead, this]
  cases params <;> try (simp [observe, member, Admission.sessionField, V2.Json.collapse, V2.Json.member?]; done)
  rename_i fields
  rw [V2.Json.collapsedMember]
  have key := bytesRoundtrip "session" (by simp [U32.max_eq]; decide +kernel)
  unfold gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from at key
  simp only [Result.ok.injEq] at key
  simp only [observe, Admission.sessionField, key, V2.Json.field?]
  cases fields.reverse.lookup "session" with
  | none => rfl
  | some v => cases v <;> simp [member, V2.Json.collapse, V2.Json.string?]

theorem welcome (c : gate.Connection) (h : gate.proto.message.Hello)
    (version : h.version.val = V2.protocolVersion)
    (engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (bs : Admission.small (Admission.authority c.access).scope) :
    let message := V2.Payload.helloObject (hello h)
    ((message.field? "version").bind V2.Json.u64? = some h.version.val) ∧
    ∃ w, gate.Connection.impl.hello c (rawInput (some message))
      (.Ok h) (toStr engine bound) = ok (.Ok (.Welcome, 0#u32, w), {c with hello := some h}) ∧
      project w = V2.Connection.welcome (Admission.authority c.access) (server c engine) := by
  intro message
  refine ⟨(V2.Payload.versionSent (hello h)).trans (congrArg some version.symm), ?_⟩
  obtain ⟨resp, next, result, matched, state⟩ := outcome c
    (some (V2.Payload.helloObject (hello h))) (.Ok h) engine bound bs
  rw [decode, V2.Payload.handshake] at matched
  cases resp with
  | Err _ => contradiction
  | Ok r =>
    rcases r with ⟨k, ch, w⟩
    obtain ⟨rfl, rfl, peer, same, rfl⟩ := state
    injection same with e
    subst peer
    exact ⟨w, result, (Prod.mk.inj (Except.ok.inj matched)).2⟩

theorem deadline (c : gate.Connection) (accepted : Nat) :
    ∃ ms active, gate.Connection.deadline c c.registry.config.limits = ok (ms, active) ∧
      (if active then some (accepted + ms / 1000000) else none) =
        V2.Connection.deadline accepted (limits c.registry.config.limits) (stage c) := by
  rcases c with ⟨_, peer, _, _, _⟩
  cases peer <;> simp [gate.Connection.deadline, core.time.Duration.from_millis, V2.Connection.deadline, stage, limits]

theorem readFrame (h : gate.proto.frame.Header) (body : Slice Std.U8) :
    gate.Connection.read (.Ok (some (h, body))) = ok (.Ok (some (h, body))) ∧
    gate.Connection.read (.Ok none) = ok (.Ok none) ∧
    gate.Connection.read (.Err false) = ok (.Ok none) ∧
    gate.Connection.read (.Err true) = ok (.Err .ProtocolError) :=
  ⟨rfl, rfl, rfl, rfl⟩

def fromWire (l : _root_.proto.limits.Limits) : gate.proto.limits.Limits :=
  ⟨l.max_frame, l.control_body, l.ring, l.input_queue, l.scrollback,
    l.continuation, l.label, l.text, l.markers, l.records, l.commands,
    l.page, l.hello_timeout, l.remove_grace, l.events, l.attachments⟩

theorem startDefaults (access : gate.Access) (version incarnation : String) :
    ∃ defaults c, _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok defaults ∧
      gate.Connection.start access ⟨⟨version, fromWire defaults⟩, incarnation⟩ = ok c ∧
      stage c = .awaiting ∧ c.subscribed = false ∧ c.channels.entries = [] ∧
      c.access = access ∧ limits c.registry.config.limits = V2.Limits.defaults ∧
      gate.Connection.deadline c c.registry.config.limits =
        ok (1000000 * V2.Limits.defaults.helloTimeout, true) := by
  obtain ⟨d, value, projected⟩ := Limits.defaults
  obtain ⟨c, start, first, same, registry, once, empty⟩ := initial access ⟨⟨version, fromWire d⟩, incarnation⟩
  have fields : limits c.registry.config.limits = V2.Limits.defaults := by
    rw [registry]; exact projected
  refine ⟨d, c, value, start, first, once, empty, same, fields, ?_⟩
  have fresh : c.hello = none := by
    unfold stage at first
    split at first <;> simp_all
  rw [← fields]
  simp [gate.Connection.deadline, core.time.Duration.from_millis, limits, fresh]

namespace Example
open V2.Connection

def peer : gate.proto.message.Hello :=
  ⟨2#u32, ⟨"cli", "2"⟩, none, ⟨Slice.from [] (by simp)⟩⟩

def hi := V2.Payload.helloObject (hello peer)
def listParams : V2.Json := .obj []
def request : Admission.Request := ⟨7#i64, "list", observe listParams⟩
def list := V2.Payload.requestObject request.id.val request.method listParams

def utf8 (j : V2.Json) := j.compact.toByteArray.data.toList.map UInt8.toBitVec

def packet (k : V2.FrameKind) (j : V2.Json) (fits : (utf8 j).length ≤ 1024) : Slice Std.U8 :=
  let h : V2.Header := ⟨k, 0, BitVec.ofNat 32 (utf8 j).length⟩
  Slice.from ((V2.encodeHeader h ++ utf8 j).map (fun b => ⟨b⟩)) (by
    simp [V2.headerLength, V2.headerLen]
    scalar_tac)

private theorem lengths : (utf8 hi).length = 69 ∧ (utf8 list).length = 36 := by
  simp [utf8, hi, list, listParams, request, V2.Payload.helloObject, V2.Payload.requestObject, V2.Payload.peerObject,
    hello, peer, V2.Json.compact, V2.protocolVersion, V2.Json.quoted, V2.Json.escaped]
  decide +kernel

def first := packet .hello hi (by have := lengths; omega)
def second := packet .request list (by have := lengths; omega)
def read (bytes : Slice Std.U8) : Option V2.Json :=
  if bytes.val.map U8.bv == utf8 hi then some hi else if bytes.val.map U8.bv == utf8 list then some list else none

private theorem parsed (k : V2.FrameKind) (j : V2.Json) (fits : (utf8 j).length ≤ 1024) :
    let h : V2.Header := ⟨k, 0, BitVec.ofNat 32 (utf8 j).length⟩
    V2.parseFrame ((packet k j fits).val.map U8.bv) V2.Limits.defaults.maxFrame = .ok (h, utf8 j) := by
  intro h
  have len : h.length.toNat = (utf8 j).length := by
    simp [h]; omega
  have payload : (packet k j fits).val.map U8.bv = V2.encodeHeader h ++ utf8 j := by
    simp [packet, h, List.map_map, Function.comp_def]
  rw [payload]
  exact V2.frameRoundTrip _ _ _ (by rw [len]; simp [V2.Limits.defaults]; omega) len

theorem helloList :
    ∃ limits c h body g w next h' payload g',
      _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok limits ∧
      gate.Connection.start .Control ⟨⟨"2", fromWire limits⟩, "a"⟩ = ok c ∧
      _root_.proto.frame.parse_frame first limits.max_frame = ok (.Ok (h, body)) ∧
      header g = headerView h ∧ body.val.map U8.bv = utf8 hi ∧ c.route g body = ok (.Ok (.Hello body)) ∧
      gate.Connection.impl.hello c (rawInput (read body)) (.Ok peer) (toStr "vt") =
        ok (.Ok (.Welcome, 0#u32, w), next) ∧
      V2.Payload.welcomeObject (project w) =
        V2.Payload.welcomeObject (V2.Connection.welcome .control (server c "vt")) ∧
      next.hello = some peer ∧
      _root_.proto.frame.parse_frame second limits.max_frame = ok (.Ok (h', payload)) ∧
      header g' = headerView h' ∧ payload.val.map U8.bv = utf8 list ∧
      read payload = some list ∧ next.route g' payload = ok (.Ok (.Request payload)) ∧
      next.envelope (.Ok request) (rawInput (read payload)) = ok (.Ok (.Ok request)) := by
  obtain ⟨limits, c, defaults, start, fresh, _, _, access, params, _⟩ := startDefaults .Control "2" "a"
  have reg : c.registry = ⟨⟨"2", fromWire limits⟩, "a"⟩ := by
    simp [gate.Connection.start, std.collections.hash.map.HashMapKVRandomStateGlobal.new] at start
    rw [← start]
  have sizes : c.registry.config.limits.max_frame.val = V2.Limits.defaults.maxFrame :=
    congrArg V2.Limits.maxFrame params
  have control : c.registry.config.limits.control_body.val = V2.Limits.defaults.controlBody :=
    congrArg V2.Limits.controlBody params
  have scope : Admission.small (Admission.authority c.access).scope := by
    simp [access, Admission.authority, V2.Authority.scope, Admission.small]
  obtain ⟨r, p, eq, routeHello⟩ := handshakeThenRequest c first fresh "vt" (by simp [U32.max_eq]; decide +kernel) scope
    read (fun _ => .Ok peer) (fun _ => .Ok request)
  rw [sizes, first, parsed] at eq
  cases r with
  | Err _ => contradiction
  | Ok pair =>
    rcases pair with ⟨h, body⟩
    obtain ⟨hh, data⟩ := Prod.mk.inj (Except.ok.inj eq)
    have accepted : route .awaiting (headerView h) c.registry.config.limits.control_body.val = .hello := by
      rw [hh, control, lengths.1]
      rfl
    obtain ⟨g, response, next, head, routed, called, _, _, follow⟩ := routeHello h body rfl accepted
    have raw : read body = some hi := by simp [read, data]
    obtain ⟨_, w, greeted, projected⟩ := welcome c peer rfl "vt" (by simp [U32.max_eq]; decide +kernel) scope
    rw [raw, hi, greeted, ok.injEq] at called
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj called
    obtain ⟨_, _, _, more⟩ := follow .Welcome (0#u32) w rfl
    obtain ⟨r', p', eq', routeList⟩ := more second
    rw [sizes, second, parsed] at eq'
    cases r' with
    | Err _ => contradiction
    | Ok pair' =>
      rcases pair' with ⟨h', payload⟩
      obtain ⟨hh', data'⟩ := Prod.mk.inj (Except.ok.inj eq')
      obtain ⟨g', out, head', routed', action, _, dispatch⟩ := routeList h' payload rfl
      rw [hh', control, lengths.2] at action
      have small : Admission.bounded c request := by
        refine ⟨by simp [request, U32.max_eq]; decide +kernel, scope, ?_⟩
        simp [request, listParams, observe, Admission.sessionField, Admission.small]
      obtain ⟨okRoute, result, sent, exactBody, approved⟩ :=
        dispatch action (by intro q eq; cases eq; exact small)
      rw [access] at approved projected
      change requestResult result = .ok (.dispatch 7) at approved
      have forwarded : result = .Ok (.Ok request) := by
        rcases result with (x | failure)
        · rcases x with (value | why)
          · have same := exactBody value rfl
            cases same
            rfl
          · simp [requestResult, Admission.decision] at approved
        · contradiction
      have fits : c.registry.config.limits.max_frame = limits.max_frame := by rw [reg]; rfl
      rw [fits] at p p'
      refine ⟨limits, c, h, body, g, w, {c with hello := some peer}, h', payload, g', defaults, start,
        p, head, data, routed, ?_,
        congrArg V2.Payload.welcomeObject projected, rfl, p', head', data', ?_, ?_, ?_⟩
      · rw [raw]
        exact greeted
      · have distinct : utf8 list ≠ utf8 hi := by
          intro same
          have := congrArg List.length same
          rw [lengths.1, lengths.2] at this
          contradiction
        simp [read, data', distinct]
      · rw [routed', okRoute]
      · rw [sent, forwarded]

end Example

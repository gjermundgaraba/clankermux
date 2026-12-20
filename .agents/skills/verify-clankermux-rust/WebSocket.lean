import Upgrade
import V2.WebSocket

open Aeneas Aeneas.Std Result

namespace Carrier

open Rendezvous

abbrev Message := gate.Message (Slice Std.U8)
abbrev Header := gate.proto.frame.Header

def message : Message → V2.Carrier.Message
  | .Binary bytes => .binary (bytes.val.map U8.bv)
  | .Ping _ => .ping
  | .Pong _ => .pong
  | .Text => .text
  | .Close _ => .close
  | .Frame => .raw

def event : gate.Feed → V2.Carrier.Inbound
  | .Frame h bytes => .frame (header h) (bytes.val.map U8.bv)
  | .Invalid => .protocolError
  | .Ignore => .ignore
  | .End => .end

def read (feed : gate.Feed) : Result (Option (core.result.Result
    (Option (Header × Slice Std.U8)) gate.proto.message.ErrorCode)) :=
  match feed with
  | .Ignore => ok none
  | .End => Aeneas.Std.bind (gate.Connection.read (.Ok none)) (fun r => ok (some r))
  | .Invalid => Aeneas.Std.bind (gate.Connection.read (.Err true)) (fun r => ok (some r))
  | .Frame h bytes => Aeneas.Std.bind (gate.Connection.read (.Ok (some (h, bytes)))) (fun r => ok (some r))

theorem control (m : Message) (nonbinary : ∀ b, m ≠ .Binary b) (limit : Nat)
    (parsed : core.result.Result Header Unit) :
    ∃ out, gate.inbound m parsed = ok out ∧ event out = V2.Carrier.inbound limit (message m) ∧
      read out = ok (match V2.Carrier.inbound limit (message m) with
        | .protocolError => some (.Err .ProtocolError)
        | .end => some (.Ok none)
        | _ => none) := by
  cases m
  · exact (nonbinary _ rfl).elim
  all_goals exact ⟨_, rfl, rfl, by simp [read, V2.Carrier.inbound, message, gate.Connection.read]⟩

private theorem content (bytes payload : Slice Std.U8) (limit : Nat) (h : V2.Header)
    (decoded : V2.parseFrame (bytes.val.map U8.bv) limit = .ok (h, payload.val.map U8.bv)) :
    gate.proto.frame.HEADER_LEN.val ≤ bytes.length ∧ bytes.drop gate.proto.frame.HEADER_LEN = payload := by
  have size : V2.headerLen ≤ (bytes.val.map U8.bv).length := by
    by_contra small
    rw [V2.parseFrame, V2.shortHeader _ _ (Nat.lt_of_not_ge small)] at decoded
    contradiction
  refine ⟨by simpa [gate.proto.frame.HEADER_LEN, Slice.length, V2.headerLen] using size, ?_⟩
  apply Slice.ext
  apply (List.map_injective_iff (f := U8.bv)).mpr (fun _ _ h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h))
  unfold V2.parseFrame at decoded
  cases h : V2.parseHeader (bytes.val.map U8.bv) limit <;> rw [h] at decoded
  · contradiction
  simp only [Bind.bind, Except.bind] at decoded
  split at decoded <;> try contradiction
  have body := (Prod.mk.inj (Except.ok.inj decoded)).2
  simpa [gate.proto.frame.HEADER_LEN, V2.headerLen, Slice.drop, List.map_drop] using body

theorem binary (c : gate.Connection) (bytes : Slice Std.U8) :
    let limit := c.registry.config.limits.max_frame
    let expected := V2.Carrier.inbound limit.val (.binary (bytes.val.map U8.bv))
    ∃ frame, _root_.proto.frame.parse_frame bytes limit = ok frame ∧
      match frame with
      | .Err _ =>
        gate.inbound (.Binary bytes) (.Err ()) = ok .Invalid ∧
        expected = .protocolError ∧ read .Invalid = ok (some (.Err .ProtocolError))
      | .Ok (h, body) =>
        ∃ g routed,
          header g = headerView h ∧
          gate.inbound (.Binary bytes) (.Ok g) = ok (.Frame g body) ∧
          event (.Frame g body) = expected ∧ read (.Frame g body) = ok (some (.Ok (some (g, body)))) ∧
          c.route g body = ok routed ∧ Rendezvous.forwarded body routed ∧
          dispatch routed = V2.Connection.route (stage c) (header g) c.registry.config.limits.control_body.val := by
  intro limit expected
  obtain ⟨frame, parsed, model, route⟩ := parsedRoute c bytes
  refine ⟨frame, parsed, ?_⟩
  rcases frame with (⟨h, body⟩|_)
  · obtain ⟨g, out, same, forwarded, unchanged, dispatch⟩ := route h body rfl
    obtain ⟨size, bytesEq⟩ := content bytes body limit.val (headerView h) model.symm
    refine ⟨g, out, same, ?_, ?_, ?_, forwarded, unchanged, by rw [same, dispatch]⟩
    · simp [gate.inbound, Slice.index_SliceIndexRangeFromUsizeSliceInst,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, size, bytesEq]
    · simp [expected, V2.Carrier.inbound, limit, ← model, event, view, frameView, same]
    · simp [read, gate.Connection.read]
  · refine ⟨rfl, ?_, by simp [read, gate.Connection.read]⟩
    simp [expected, V2.Carrier.inbound, limit, ← model, view]

theorem outbound (bytes : Slice Std.U8) :
    gate.outbound bytes = ok (.Binary bytes) := rfl

theorem transport (invalid : Bool) :
    gate.other (.Capacity ()) = ok true ∧ gate.other (.Io invalid) = ok invalid ∧
      gate.other .Other = ok false ∧ gate.Connection.read (.Err invalid) =
        ok (if invalid then .Err .ProtocolError else .Ok none) := by
  cases invalid <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Carrier

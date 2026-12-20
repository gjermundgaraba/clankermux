import V2.Detach
import Delivery.Funs
import Conn

open Aeneas Aeneas.Std Result

namespace DetachProof

namespace Strict

def classify (s : Slice Std.U8) (answer : Option (String × Option String)) :
    Option delivery.proto.message.Closed :=
  (V2.Detach.detached (delivery.bytes s) answer).map fun m => ⟨.Detached, m⟩

theorem checked (s : Slice Std.U8) (oracle : delivery.Decode) :
    delivery.detached s oracle = ok (classify s (oracle s)) := by
  cases h : String.fromUTF8? (delivery.bytes s) <;> cases j : oracle s
  all_goals try rename_i item; rcases item with ⟨r, m⟩
  all_goals
    simp [delivery.detached, classify, V2.Detach.detached, V2.AttachmentEnd.Reason.name, delivery.decode_object, delivery.core.str.converts.from_utf8,
      j, h, core.result.Result.ok, delivery.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
      delivery.core.bool.Bool.then_some, RustString.toStr_inj]
  by_cases same : r = "detached"
  · subst r
    have bound : "detached".toByteArray.size ≤ Std.U32.max := by rw [Std.U32.max_eq]; decide +kernel
    simpa using bound
  · simp [same]

end Strict

namespace Bounded
open delivery

theorem frame (kind : delivery.proto.frame.FrameType) (k : Std.U32) (v : Bytes) (fits : v.val.length ≤ Std.U32.max) :
    ∃ f, Frame.new kind k v = ok f ∧ f.header.channel = k ∧
      f.header.frame_type = kind ∧ f.header.length.val = v.val.length ∧ f.payload = v := by
  have cast := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
    (alloc.vec.Vec.len v)
  obtain ⟨res, run, yes, _⟩ := specResult cast
  obtain ⟨n, rfl, size⟩ := yes (by simpa using fits)
  rw [Frame.new, run]
  simp [core.result.Result.expect, size]

theorem same (v b : Bytes) (h : b.val.length ≤ v.val.length) :
    (overwrite v b h).val.length = v.val.length := by
  simp [overwrite, Nat.add_sub_of_le h]

theorem written (v b : Bytes) (h : b.val.length ≤ v.val.length) :
    ∃ n, alloc.vec.Vec.len v - left v b = ok n ∧
      alloc.vec.Vec.truncate alloc.alloc.Global (overwrite v b h) n = ok b := by
  have eq : (left v b).val = v.val.length - b.val.length := by simp [left]
  obtain ⟨n, sub, length⟩ := specResult
    (UScalar.sub_spec (x := alloc.vec.Vec.len v) (y := left v b) (by scalar_tac))
  refine ⟨n, sub, ?_⟩
  have amount : n.val = b.val.length := by scalar_tac
  simp [alloc.vec.Vec.truncate, overwrite, amount]

def event (message : Option String) (v : Bytes) : Seen := ⟨true, message, v.val.length, v⟩

def final (f : Frame) (k : Std.U32) (v : Bytes) :=
  f.header.channel = k ∧ f.header.frame_type = .Closed ∧
    f.header.length.val = v.val.length ∧ f.payload = v

theorem once (hdr : delivery.proto.frame.Header) (k : Std.U32) (v b : Bytes)
    (message : Option String) (next : List Outcome) (seen : List Seen)
    (fits : v.val.length ≤ Std.U32.max) (room : b.val.length ≤ v.val.length) :
    ∃ f, final f k b ∧ delivery.rewrite ⟨hdr, v⟩ k ⟨.Detached, message⟩
      ⟨⟨b, true⟩::next, seen⟩ = ok (f, ⟨next, seen ++ [event message v]⟩) := by
  obtain ⟨f, created, result⟩ := frame .Closed k b (Nat.le_trans room fits)
  obtain ⟨n, sub, crop⟩ := written v b room
  refine ⟨f, result, ?_⟩
  have call : serde_json.to_writer ⟨v.slice.len⟩ ⟨.Detached, message⟩ v ⟨⟨b, true⟩::next, seen⟩ =
    ok (.Ok (), ⟨left v b⟩, overwrite v b room, ⟨next, seen ++ [event message v]⟩) := by
    rw [serde_json.to_writer]
    simp [room, observed, event, show v.slice.val = v.val by rfl]
  rw [delivery.rewrite]
  simp [alloc.vec.Vec.as_mut_slice, Window.new, call, core.result.Result.is_err, Window.len, sub, crop, created]

theorem retry (hdr : delivery.proto.frame.Header) (k : Std.U32) (v partialBytes b : Bytes)
    (message : Option String) (next : List Outcome) (seen : List Seen)
    (fits : v.val.length ≤ Std.U32.max) (partialRoom : partialBytes.val.length ≤ v.val.length)
    (room : b.val.length ≤ v.val.length) :
    let after := overwrite v partialBytes partialRoom
    ∃ f, final f k b ∧ delivery.rewrite ⟨hdr, v⟩ k ⟨.Detached, message⟩
      ⟨⟨partialBytes, false⟩::⟨b, true⟩::next, seen⟩ =
        ok (f, ⟨next, seen ++ [event message v, event none after]⟩) := by
  intro after
  have size : after.val.length = v.val.length := same v partialBytes partialRoom
  have avail : b.val.length ≤ after.val.length := by simpa [size] using room
  obtain ⟨f, created, result⟩ := frame .Closed k b (Nat.le_trans room fits)
  obtain ⟨n, sub, crop⟩ := written after b avail
  have limitEq : alloc.vec.Vec.len v = alloc.vec.Vec.len after := by
    apply UScalar.eq_of_val_eq
    simp [size]
  refine ⟨f, result, ?_⟩
  have first : serde_json.to_writer ⟨v.slice.len⟩ ⟨.Detached, message⟩ v
    ⟨⟨partialBytes, false⟩::⟨b, true⟩::next, seen⟩ =
    ok (.Err (), ⟨left v partialBytes⟩, after, ⟨⟨b, true⟩::next, seen ++ [event message v]⟩) := by
    rw [serde_json.to_writer]
    simp [partialRoom, observed, event, after, show v.slice.val = v.val by rfl]
  have second : serde_json.to_writer ⟨after.slice.len⟩ ⟨.Detached, none⟩ after
    ⟨⟨b, true⟩::next, seen ++ [event message v]⟩ =
    ok (.Ok (), ⟨left after b⟩, overwrite after b avail, ⟨next, seen ++ [event message v, event none after]⟩) := by
    rw [serde_json.to_writer]
    simp [avail, observed, event, show after.slice.val = after.val by rfl]
  rw [delivery.rewrite]
  simp [alloc.vec.Vec.as_mut_slice, Window.new, first, second, core.result.Result.is_err,
    core.result.Result.expect, Window.len, limitEq, sub, crop, created]

end Bounded

open V2.Detach delivery

def encoded (j : V2.Json) (h : j.bytes ≤ Std.U32.max) : delivery.Bytes :=
  ⟨toStr j.compact (by simpa [V2.Json.bytes] using h)⟩

theorem length (j : V2.Json) (h : j.bytes ≤ Std.U32.max) :
    (encoded j h).val.length = j.bytes := by
  simp [encoded, alloc.vec.Vec.val, toStr, V2.Json.bytes, ByteArray.length_toList]

theorem bytes (j : V2.Json) (h : j.bytes ≤ Std.U32.max) :
    delivery.bytes (encoded j h).slice = j.compact.toByteArray := by
  simp only [delivery.bytes, encoded, toStr, RustString.bytes, Slice.val, Slice.from,
    Data.ListN.ListN.from_to_inverse, List.map_map, Function.comp_def]
  change ByteArray.mk ((List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _).toArray) = _
  simp

theorem small : loss.bytes ≤ Std.U32.max := by rw [sizes.2, Std.U32.max_eq]; decide +kernel

def slot : delivery.Bytes := encoded loss small

def canonical (msg : Option String) : delivery.Bytes :=
  encoded (ending (allowed msg)) ((fits msg).trans small)

def failedPrefix (msg : Option String) (prefixBytes : delivery.Bytes) : Option delivery.Bytes :=
  if (ending msg).bytes ≤ loss.bytes then none else some prefixBytes

def attempts (rejected : Option Bytes) (last : Bytes) : List delivery.Outcome :=
  rejected.toList.map (fun b => ⟨b, false⟩) ++ [⟨last, true⟩]

def history (msg : Option String) (v : Bytes) : Option Bytes → List delivery.Seen
  | none => [Bounded.event msg v]
  | some part => if h : part.val.length ≤ v.val.length
      then [Bounded.event msg v, Bounded.event none (delivery.overwrite v part h)]
      else []

def encodeLoss : Loss := fun text =>
  let body := V2.Detach.failure .tooSlow text
  if h : body.bytes ≤ Std.U32.max then some (encoded body h) else none

def fallback (k : Std.U32) : Frame := ⟨⟨.Error, k, 74#u32⟩, slot⟩

theorem lost (k : Std.U32) :
    loss_frame k (toStr fullMessage) encodeLoss = ok (fallback k) := by
  have size : slot.val.length = 74 := (length _ _).trans sizes.2
  have fin : slot.val.length ≤ Std.U32.max := (length _ _).le.trans small
  obtain ⟨⟨⟨tag, channel, len⟩, v⟩, make, hc, ht, hl, hv⟩ := Bounded.frame .Error k slot fin
  change channel = k at hc
  change tag = .Error at ht
  change len.val = slot.val.length at hl
  change v = slot at hv
  have hn : len = 74#u32 := UScalar.eq_of_val_eq (hl.trans size)
  subst channel tag len v
  have coded : encodeLoss fullMessage = some slot := by
    change (if h : loss.bytes ≤ Std.U32.max then some (encoded loss h) else none) = some slot
    rw [dite_eq_left small]
    rfl
  simp [loss_frame, core.convert.IntoFrom.into, delivery.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    Rendezvous.bytesRoundtrip, serde_json.to_vec, coded, core.result.Result.expect, make, fallback]

def closed (k len : Std.U32) (payload : Bytes) : Frame :=
  ⟨⟨.Closed, k, len⟩, payload⟩

theorem selected (k len : Std.U32) (v : Bytes) (o : Decode) (writer : Oracle) :
    overflow_frame (closed k len v) o encodeLoss writer =
      match V2.Detach.detached (delivery.bytes v.slice) (o v.slice) with
      | none => ok (fallback k, writer)
      | some msg => delivery.rewrite (fallback k) k ⟨.Detached, msg⟩ writer := by
  rw [overflow_frame]
  erw [lost]
  simp [closed, delivery.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    delivery.proto.frame.FrameType.read_discriminant, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Strict.checked, Strict.classify, show alloc.vec.Vec.deref v = v.slice by apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl]
  cases V2.Detach.detached (delivery.bytes v.slice) (o v.slice) <;> rfl

def offered (id : Std.Usize) (k len : Std.U32) (v : Bytes) (tx : delivery.Reply) (o : Decode) (writer : Oracle)
    (accepts : Bool) :=
  delivery.route ⟨⟨k, some (.Open ⟨id, tx⟩)⟩⟩ ⟨false, accepts⟩ (closed k len v) ⟨none, none, none⟩ o encodeLoss writer

def observed (id : Std.Usize) (k : Std.U32) (accepts : Bool) (n : Std.Usize) (accepted tail : Option Frame) (writer : Oracle) :
    Result (core.result.Result Unit delivery.Error × Routes × Outgoing × Trace × Oracle) :=
  ok (.Ok (), ⟨⟨k, none⟩⟩, ⟨false, accepts⟩, ⟨some (id, n), accepted, tail.map (id, ·)⟩, writer)

theorem route (id : Std.Usize) (k len : Std.U32) (v : Bytes) (o : Decode) (writer : Oracle) (accepts : Bool)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max) :
    ∃ n, n.val = V2.headerLen + v.val.length ∧
      offered id k len v .Ready o writer accepts =
        observed id k accepts n (some (closed k len v)) none writer ∧
      offered id k len v .Closed o writer accepts = observed id k accepts n none none writer ∧
      ∀ tail after, overflow_frame (closed k len v) o encodeLoss writer = ok (tail, after) →
        offered id k len v .Full o writer accepts = observed id k accepts n none (some tail) after := by
  unfold V2.headerLen at *
  obtain ⟨n, sum, size⟩ := specResult
    (UScalar.add_spec (x := 10#usize) (y := alloc.vec.Vec.len v) (by scalar_tac))
  refine ⟨n, by simpa using size, ?_⟩
  simp [offered, delivery.route, closed, ch, Slots.get, delivery.core.option.Option.as_ref,
    delivery.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq, delivery.proto.frame.FrameType.read_discriminant,
    delivery.proto.frame.HEADER_LEN, sum, Sender.send, Sender.end, Slots.insert, Slots.remove,
    delivery.core.option.Option.replace, core.option.Option.take, observed]
  intro tail after observedTail
  rw [observedTail]
  simp

theorem ignored (k len : Std.U32) (v : Bytes) (o : Decode) (writer : Oracle)
    (outgoing : Outgoing) (seen : Trace) (ch : k ≠ 0#u32) :
    delivery.route ⟨⟨k, some .Closing⟩⟩ outgoing (closed k len v) seen o encodeLoss writer =
      ok (.Ok (), ⟨⟨k, none⟩⟩, outgoing, seen, writer) ∧
    delivery.route ⟨⟨k, none⟩⟩ outgoing (closed k len v) seen o encodeLoss writer =
      ok (.Ok (), ⟨⟨k, none⟩⟩, outgoing, seen, writer) := by
  simp [delivery.route, closed, ch, Slots.get, delivery.core.option.Option.as_ref,
    delivery.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq, delivery.proto.frame.FrameType.read_discriminant,
    Slots.remove, core.option.Option.take]

def codec (msg : Option String) (part : Bytes) : Oracle :=
  ⟨attempts (failedPrefix msg part) (canonical msg), []⟩

def recorded (msg : Option String) (part : Bytes) : Oracle :=
  ⟨[], history msg slot (failedPrefix msg part)⟩

theorem written (k : Std.U32) (msg : Option String) (part : Bytes) (cap : part.val.length ≤ 74) :
    ∃ f, delivery.rewrite (fallback k) k ⟨.Detached, msg⟩ (codec msg part) =
      ok (f, recorded msg part) ∧ Bounded.final f k (canonical msg) := by
  have size : slot.val.length = 74 := (length _ _).trans sizes.2
  have fin : slot.val.length ≤ Std.U32.max := (length _ _).le.trans small
  have last : (canonical msg).val.length ≤ slot.val.length := by
    rw [canonical, length, size, ←sizes.2]
    exact fits msg
  have h : part.val.length ≤ slot.val.length := by exact cap.trans size.ge
  unfold codec recorded
  cases hp : failedPrefix msg part with
  | none =>
    obtain ⟨f, result, wrote⟩ := Bounded.once (fallback k).header k slot (canonical msg) msg [] [] fin last
    exact ⟨f, wrote, result⟩
  | some p =>
    have eq : part = p := by unfold failedPrefix at hp; split at hp <;> simp_all
    subst p
    obtain ⟨f, result, wrote⟩ := Bounded.retry (fallback k).header k slot part (canonical msg) msg [] [] fin h last
    refine ⟨f, ?_, result⟩
    rw [history, dite_eq_left h]
    exact wrote

def response : Offer → delivery.Reply
  | .admitted => .Ready
  | .full => .Full
  | .closed => .Closed

def script (v : Bytes) (o : Decode) (part : Bytes) : Oracle :=
  match V2.Detach.detached (delivery.bytes v.slice) (o v.slice) with
  | some msg => codec msg part
  | none => ⟨[], []⟩

def payloadBytes (v : Bytes) : ByteArray :=
  ⟨(v.val.map fun b => UInt8.ofNat b.val).toArray⟩

theorem payload (v : Bytes) : delivery.bytes v.slice = payloadBytes v := rfl

def matchesDelivery (k len : Std.U32) (v : Bytes) (accepted tail : Option Frame) :
    Delivery → Prop
  | .original => accepted = some ⟨⟨.Closed, k, len⟩, v⟩ ∧ tail = none
  | .none => accepted = none ∧ tail = none
  | .tooSlow => accepted = none ∧ ∃ f, tail = some f ∧
      f.header.channel = k ∧ f.header.frame_type = .Error ∧
      f.header.length.val = loss.bytes ∧ payloadBytes f.payload = loss.compact.toByteArray
  | .overflow text =>
    accepted = none ∧ ∃ f, tail = some f ∧
      f.header.channel = k ∧ f.header.frame_type = .Closed ∧
      f.header.length.val = (ending text).bytes ∧ f.payload.val.length ≤ 74 ∧
      payloadBytes f.payload = (ending text).compact.toByteArray

theorem conforms (id : Std.Usize) (k len : Std.U32) (v : Bytes) (o : Decode) (accepts : Bool) (result : Offer)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (part : Bytes) (cap : part.val.length ≤ 74) :
    ∃ n accepted tail after,
      n.val = V2.headerLen + v.val.length ∧
      offered id k len v (response result) o (script v o part) accepts =
        observed id k accepts n accepted tail after ∧
      matchesDelivery k len v accepted tail
        (dispatch result (payloadBytes v) (o v.slice)) := by
  rw [← payload]
  obtain ⟨n, charge, ready, gone, rejected⟩ := route id k len v o (script v o part) accepts ch room
  cases result with
  | admitted => exact ⟨n, _, _, _, charge, ready, rfl, rfl⟩
  | closed => exact ⟨n, _, _, _, charge, gone, rfl, rfl⟩
  | full =>
    unfold dispatch
    cases selectedBody : V2.Detach.detached (delivery.bytes v.slice) (o v.slice) with
    | none =>
      have lostFrame := rejected (fallback k) (script v o part) (by rw [selected, selectedBody])
      exact ⟨n, _, _, _, charge, lostFrame, rfl, _, rfl, rfl, rfl, sizes.2.symm, bytes loss small⟩
    | some text =>
      obtain ⟨f, run, hk, ht, hl, hb⟩ := written k text part cap
      have stop := rejected f (recorded text part) (by rw [selected, selectedBody, script, selectedBody]; exact run)
      refine ⟨n, _, _, _, charge, stop, rfl, f, rfl, hk, ht, hl.trans (length _ _), ?_, ?_⟩
      · rw [hb, canonical, length, ←sizes.2]
        exact fits text
      · rw [hb]
        exact bytes _ _

theorem different (k len key : Std.U32) (v : Bytes) (o : Decode) (writer : Oracle)
    (outgoing : Outgoing) (seen : Trace) (state : Option Channel)
    (ch : k ≠ 0#u32) (other : key ≠ k) :
    delivery.route ⟨⟨key, state⟩⟩ outgoing (closed k len v) seen o encodeLoss writer =
      ok (.Ok (), ⟨⟨key, state⟩⟩, outgoing, seen, writer) := by
  simp [delivery.route, closed, ch, Slots.get, other]

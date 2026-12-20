import BudgetTraffic

open Aeneas Aeneas.Std Result V2.Writer WriterProof

namespace Budget.Example

theorem capFromBytes {source : Std.U64} {expected : Std.Usize}
    (same : source.val = expected.val) : gate.proto.limits.cap source = ok expected := by
  obtain ⟨actual, got, value⟩ := capV2 source
  have eq : actual = expected := by
    apply UScalar.eq_of_val_eq
    rw [value, same, V2.cap, Nat.min_eq_left (by scalar_tac : expected.val ≤ Std.Usize.max)]
  exact eq ▸ got

def id := 1#i64
def body := V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
    ⟨1, 0⟩ (.inl ⟨[], none⟩))

theorem lengths : body.bytes = 55 ∧ (oversizeError id.val).bytes = 68 ∧
    (replaced 54 id.val).bytes = 75 := by
  have size : (oversizeError id.val).bytes = 68 := by
    simp [V2.Json.bytes, oversizeError, V2.Payload.errorObject, id, V2.ErrorCode.name, V2.Json.compact,
      V2.Json.quoted, V2.Json.escaped]
    decide +kernel
  rw [size, replaced, size]
  simp [V2.Json.bytes, V2.Writing.detail, V2.Payload.errorObject, body, V2.Payload.replyObject,
    V2.Payload.subscribedObject, V2.Payload.pageFields, id, V2.ErrorCode.name, V2.Json.compact,
    V2.Json.quoted, V2.Json.escaped]
  decide +kernel

def packet (k : V2.FrameKind) (j : V2.Json) (small : j.bytes ≤ 2048) : Frame :=
  let wire := V2.encodeHeader ⟨k, 0, BitVec.ofNat 32 j.bytes⟩ ++
    j.compact.toByteArray.data.toList.map UInt8.toBitVec
  ⟨Slice.from (wire.map (fun b => ⟨b⟩)) (by
    simp [wire, V2.headerLength, V2.headerLen]
    unfold V2.Json.bytes at small
    scalar_tac)⟩

theorem shape (k : V2.FrameKind) (j : V2.Json) (small : j.bytes ≤ 2048) :
    frame k j (bytes (packet k j small)) ∧ Encoded (packet k j small).slice j.bytes := by
  unfold V2.Json.bytes at small
  simp [frame, V2.Json.bytes, bytes, packet, Encoded, alloc.vec.Vec.val, Slice.len, StreamProof.byte, List.map_map,
    Function.comp_def, V2.headerLength, V2.headerLen]
  omega

def w : writer.Writer := ⟨54#usize, 0#usize⟩
def chosen := packet .error (replaced 54 id.val) (by have := lengths; omega)

def registry : entry.journal.Registry :=
  ⟨⟨{ Journal.Example.registry.config.limits with
      max_frame := 54#u64, page := 32#u64,
      control_body := 65536#u64, hello_timeout := 10000#u64 }⟩, "live"⟩

def viewer : entry.journal.Writer := ⟨7#u64, ⟨[], 0⟩, ⟨[], 0⟩⟩
def empty : Journal.Subscribers := .from [] (by simp)
def view : entry.pages.Registry :=
  ⟨⟨registry.config.limits⟩, ⟨.from [] (by simp)⟩, false,
    fun s => (V2.Payload.sessionObject (Pages.project s)).compact.toByteArray.data.toList.map (fun b => ⟨b.toBitVec⟩)⟩

theorem substitution :
    ∃ state first last next sub t q, entry.journal.init = ok state ∧
      view.page_of view.state none = ok first ∧ Pages.page first = ⟨[], none⟩ ∧
      entry.journal.request registry viewer id ⟨none, none⟩ false state first empty = ok (last, true, next) ∧
      next.val = [last] ∧ last.trace.items = [.Reply id sub] ∧
      replyJson (.Reply id sub) = some body ∧
      frame .error (replaced 54 id.val) (bytes chosen) ∧ w.send chosen false (.Ok ()) blank = ok (true, t) ∧
      (bytes chosen).length = 85 ∧
      let delta : Delta EncodedCall := ⟨7, (.Reply id sub, bytes chosen), true⟩
      Step 7 54 (.Reply id sub) none delta ∧
      Traffic 7 54 Prod.snd .initial [delta] q ∧ q.queued = 85 := by
  obtain ⟨state, init, valid⟩ := Journal.initial registry.config.limits
  have cap : gate.proto.limits.cap registry.config.limits.max_frame = ok w.max_frame :=
    capFromBytes rfl
  have b : body.bytes ≤ 2048 := by have := lengths; omega
  have e : (oversizeError id.val).bytes ≤ 2048 := by have := lengths; omega
  have r : (replaced 54 id.val).bytes ≤ 2048 := by have := lengths; omega
  let before := packet .reply body b
  let detail := packet .error (oversizeError id.val) e
  have frames : Observed 54 id.val body before detail chosen :=
    ⟨(shape .reply _ b).1, fun _ => (shape .error _ e).1, fun _ _ => (shape .error _ r).1⟩
  have chosenFrame : outgoing w.max_frame.val id.val body before detail chosen = chosen := by
    unfold outgoing
    rw [lengths.1, lengths.2.1]
    rfl
  have charged : (bytes chosen).length = 85 := by
    rw [chosen, frameCharge _ _ _ (shape .error _ r).1, lengths.2.2]
    rfl
  have room : w.queued.val + chosen.val.length ≤ Std.Usize.max := by
    simp [bytes] at charged
    simp [w, charged]
    scalar_tac
  have count : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  have ready : Pages.Ready sessionSize view none := by
    refine ⟨?_, ?_, ?_⟩
    · intro t h
      change t ∈ ([] : List entry.pages.Session) at h
      contradiction
    · intro s
      simp [view, sessionSize, V2.Pages.encoded, V2.Json.bytes]
    · exact Nat.zero_le _
  obtain ⟨first, next, last, sub, made, page, requested, active, identity, _, trace, raw, _, _, _, _, offer⟩ :=
    subscription (start := .initial) (r := registry) valid count viewer id ready rfl false empty
      (by simp [empty]; scalar_tac) w cap before detail chosen (.Ok ()) .empty rfl rfl
      (by simp [w, highWater]; scalar_tac)
  obtain ⟨failed, _, accepted, t, sent, step, saw, more⟩ := offer frames (by
    change w.queued.val + (outgoing w.max_frame.val id.val body before detail chosen).val.length ≤ Std.Usize.max
    rw [chosenFrame]; exact room)
  change frame (selectedKind w.max_frame.val body) (selectedJson w.max_frame.val id.val body)
    (bytes (outgoing w.max_frame.val id.val body before detail chosen)) at failed
  have selected : outgoing w.max_frame.val id.val
      (V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
        (Journal.publicationCut view.config.limits []) (.inl (Pages.model sessionSize view none))))
        before detail chosen = chosen := chosenFrame
  rw [selected] at sent step saw more
  rw [chosenFrame, selectedKind, selectedJson, lengths.1] at failed
  rw [identity] at step more
  rw [saw] at more
  have yes : accepted = true := congrArg V2.Writer.Offer.accepted saw
  subst accepted
  exact ⟨state, first, last, next, sub, t, _, init, made, page, requested, active, trace, raw, failed, sent, charged,
    step, more, by simp [Queue.initial, Queue.offer, send, charged]⟩

def invalid : Std.I64 := ⟨-7#64⟩
def params : entry.proto.message.SubscribeParams := ⟨some 42#u64, some "live"⟩
def message := "after 42 is above the latest event, 0"
def diagnosticBody := problem invalid message

theorem diagnosticLength : diagnosticBody.bytes = 84 := by
  simp [V2.Json.bytes, diagnosticBody, problem, V2.Payload.errorObject, invalid, message,
    V2.ErrorCode.name, V2.Json.compact, V2.Json.quoted, V2.Json.escaped]
  decide +kernel

def diagnosticFrame := packet .error diagnosticBody (by rw [diagnosticLength]; decide)

theorem refusal (limits : entry.proto.limits.Limits) (standard : limits.max_frame.val = 1048576) :
    let registry : entry.journal.Registry := ⟨⟨limits⟩, "live"⟩
    let out : writer.Writer := ⟨1048576#usize, 0#usize⟩
    let first : entry.proto.message.Page := ⟨.from [] (by simp), none⟩
    let call := entry.journal.Call.Reject invalid .InvalidRequest message
    ∃ state last next t q, entry.journal.init = ok state ∧
      entry.journal.request registry viewer invalid params false state first empty = ok (last, false, next) ∧
      next.val = [] ∧ last.trace.items = [call] ∧
      frame .error diagnosticBody (bytes diagnosticFrame) ∧
      out.send diagnosticFrame false (.Err ()) blank = ok (false, t) ∧
      let delta : Delta EncodedCall := ⟨7, (call, bytes diagnosticFrame), false⟩
      Step 7 1048576 call none delta ∧
      Traffic 7 1048576 Prod.snd .initial [delta] q ∧
      q.queued = 94 ∧ q.refused = 94 ∧ q.pending = [] ∧ q.receiverClosed = true := by
  intro r out first call
  obtain ⟨state, init, valid⟩ := Journal.initial limits
  have cap : gate.proto.limits.cap limits.max_frame = ok out.max_frame :=
    capFromBytes standard
  have invalidCall : Journal.decision r [] false params = .invalidRequest := by
    simp [Journal.decision, params, r, V2.Journal.subscribe, Journal.publicationCut]
    rfl
  have count : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  obtain ⟨next, last, latest, endSeq, request, prior, identity, _, trace, _, offer⟩ :=
    rejected (start := .initial) (r := r) valid count viewer invalid first params false empty
      (by simp [empty]; scalar_tac) invalidCall out cap diagnosticFrame diagnosticFrame (.Err ())
      .empty rfl rfl (by simp [out, highWater]; scalar_tac)
  have text : Journal.reason params false latest = message := by
    simp [Journal.reason, params, endSeq]
    rfl
  rw [text] at trace offer
  have fits : (problem invalid message).bytes ≤ out.max_frame.val := by
    change diagnosticBody.bytes ≤ 1048576
    rw [diagnosticLength]; decide
  have raw : frame .error diagnosticBody (bytes diagnosticFrame) :=
    (shape .error diagnosticBody (by rw [diagnosticLength]; decide)).1
  have size : (bytes diagnosticFrame).length = 94 := by
    rw [frameCharge _ _ _ raw, diagnosticLength]; rfl
  simp only [errorPacket, ite_eq_left fits] at offer
  obtain ⟨_, _, accepted, t, sent, step, saw, more⟩ := offer raw
    (fun over => False.elim (Nat.not_lt_of_ge fits over)) (by
      simp [bytes] at size
      simp [out, size]; scalar_tac)
  rw [identity] at step more
  rw [saw] at more
  have no : accepted = false := congrArg V2.Writer.Offer.accepted saw
  subst accepted
  exact ⟨state, last, next, t, _, init, request, prior, trace, raw, sent, step, more,
    by simp [Queue.initial, Queue.offer, send, size]⟩

end Budget.Example

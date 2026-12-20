import BudgetExample
import PagesExample
import Publication

open Aeneas Aeneas.Std Result V2.Writer WriterProof
open Pages (listed full)
open Pages.Example (parked)
open V2.Payload (sessionObject optionalField sizeObject)

namespace Budget.Example

def arg := String.ofList (List.replicate 900 'x')

theorem argLength (n : Nat) :
    (V2.Json.quoted (String.ofList (List.replicate n 'x'))).utf8ByteSize = n + 2 := by
  have h := V2.Json.stringCost (String.ofList (List.replicate n 'x'))
  rw [V2.Json.bytes, V2.Json.compact, V2.Json.stringBytes, V2.Json.textBytes, String.toList_ofList,
    List.map_replicate, List.sum_replicate_nat] at h
  simpa [show V2.Json.charBytes 'x' = 1 from rfl] using h

def padded (x : String) : entry.pages.Session :=
  { parked "a" with
    argv := .from ["/bin/sh", "-c", "exec cat", x]
      (by simp; scalar_tac) }

def large := padded arg

def limited : entry.pages.Registry :=
  { view with
    config := ⟨{registry.config.limits with max_frame := 1024#u64, text := 2#u64}⟩
    state := ⟨.from [("a", .Standalone large)] (by simp; scalar_tac)⟩ }

def firstPage : V2.Pages.Page := ⟨[listed large], none⟩

def fullBody := V2.Payload.replyObject 1 (V2.Payload.subscribedObject sessionObject ⟨1, 0⟩ (.inl firstPage))

theorem largeItem : sessionSize (listed large) = 1129 := by
  suffices sized : ∀ x, (V2.Json.quoted x).utf8ByteSize = 902 → sessionSize (listed (padded x)) = 1129 from
    sized arg (argLength 900)
  intro x cost
  simp [sessionSize, V2.Pages.encoded, listed, full, padded, parked, V2.Session.view, sessionObject, optionalField,
    sizeObject, alloc.vec.Vec.from_val, alloc.vec.Vec.new, V2.Json.bytes, V2.Json.compact]
  rw [cost]
  decide +kernel

theorem fullLength : fullBody.bytes = 1184 := by
  suffices sized : ∀ s : V2.Session, sessionSize s = 1129 →
      (V2.Payload.replyObject 1 (V2.Payload.subscribedObject sessionObject ⟨1,0⟩
        (.inl ⟨[s], none⟩))).bytes = 1184 from sized _ largeItem
  intro s size
  unfold sessionSize V2.Pages.encoded V2.Json.bytes at size
  simp [V2.Payload.replyObject, V2.Payload.subscribedObject, V2.Payload.pageFields,
    V2.Json.bytes, V2.Json.compact]
  rw [size]
  decide +kernel

theorem compactReady : Pages.Ready sessionSize limited none ∧ Pages.model sessionSize limited none = firstPage := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro t h
      change t ∈ [large] at h
      obtain rfl := List.mem_singleton.mp h
      have h := Pages.Example.ready.valid (parked "a") (show parked "a" ∈ [parked "a", parked "c"] by simp)
      exact ⟨h.titleLen, h.pathLen, h.ring, h.offset⟩
    · intro s
      simp [limited, view, sessionSize, V2.Pages.encoded, V2.Json.bytes]
    · change sessionSize (listed large) + 1 + 0 ≤ Std.Usize.max
      rw [largeItem]
      scalar_tac
  · have count : min limited.config.limits.page.val Std.Usize.max = 32 := by
      change min 32 Std.Usize.max = 32; scalar_tac
    rw [Pages.model, count]
    rfl

def firstRequest : entry.journal.Registry := ⟨⟨limited.config.limits⟩, "live"⟩

def oneEvent : entry.journal.Writer := {viewer with remaining := ⟨[()], 0⟩}

def failure := packet .error (oversizeError id.val) (by rw [lengths.2.1]; decide)

theorem stillSubscribed (event : Journal.Frame) :
    let out : writer.Writer := ⟨1024#usize, 0#usize⟩
    ∃ state first last registered sub t q next,
      entry.journal.init = ok state ∧ limited.page_of limited.state none = ok first ∧
      Pages.page first = firstPage ∧
      entry.journal.request firstRequest oneEvent id ⟨none, none⟩ false state first empty =
        ok (last, true, registered) ∧
      replyJson (.Reply id sub) = some fullBody ∧ 1024 < fullBody.bytes ∧
      frame .error (oversizeError id.val) (bytes failure) ∧
      V2.ErrorCode.limitExceeded ∉ V2.Payload.advertisedErrors .subscribe ∧
      out.send failure false (.Ok ()) blank = ok (true, t) ∧
      let delta : Delta EncodedCall := ⟨7, (.Reply id sub, bytes failure), true⟩
      Step 7 1024 (.Reply id sub) none delta ∧
      Traffic 7 1024 Prod.snd .initial [delta] q ∧ q.queued = 78 ∧
      registered.val = [last] ∧ last.id.val = 7 ∧
      entry.journal.publication.fanout registered event =
        ok (⟨[Publication.sent event last], 0⟩, next) ∧
      (Publication.sent event last).trace.items = [.Reply id sub, .Send event] ∧
      next.val = [Publication.sent event last] := by
  intro out
  obtain ⟨state, init, valid⟩ := Journal.initial firstRequest.config.limits
  have cap : gate.proto.limits.cap firstRequest.config.limits.max_frame = ok out.max_frame :=
    capFromBytes rfl
  have count : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  obtain ⟨first, registered, last, sub, made, listed, requested, active, identity, tokens, trace, raw,
    _, _, _, _, offer⟩ := subscription (start := .initial) (r := firstRequest) valid count oneEvent id
      compactReady.1 rfl false empty (by simp [empty]; scalar_tac) out cap
      (packet .reply fullBody (by rw [fullLength]; decide)) failure failure (.Ok ()) .empty rfl rfl
      (by simp [out, highWater]; scalar_tac)
  rw [compactReady.2] at listed raw offer
  have big : 1024 < fullBody.bytes := by rw [fullLength]; decide
  have small : (oversizeError id.val).bytes ≤ 1024 := by rw [lengths.2.1]; decide
  let before := packet .reply fullBody (by rw [fullLength]; decide)
  have good : frame .error (oversizeError id.val) (bytes failure) :=
    (shape .error _ (by rw [lengths.2.1]; decide)).1
  have observed : Observed 1024 id.val fullBody before failure failure :=
    ⟨(shape .reply _ (by rw [fullLength]; decide)).1, fun _ => good,
      fun _ h => False.elim (Nat.not_lt_of_ge small h)⟩
  have selected : outgoing out.max_frame.val id.val fullBody before failure failure = failure := by
    change outgoing 1024 _ _ _ _ _ = _
    rw [outgoing, ite_eq_right (Nat.not_le.mpr big), ite_eq_left small]
  have charged : (bytes failure).length = 78 := by
    rw [frameCharge _ _ _ good, lengths.2.1]; rfl
  obtain ⟨_, _, accepted, t, sent, step, saw, more⟩ := offer observed (by
    change out.queued.val + (outgoing out.max_frame.val id.val fullBody before failure failure).val.length ≤ _
    rw [selected]
    simp [bytes] at charged
    simp [out, charged]; scalar_tac)
  have decision : outgoing out.max_frame.val id.val
      (V2.Payload.replyObject id.val (V2.Payload.subscribedObject sessionObject
        (Journal.publicationCut limited.config.limits []) (.inl firstPage)))
      before failure failure = failure := selected
  rw [decision] at sent step saw more
  rw [identity] at step more
  rw [saw] at more
  have yes : accepted = true := congrArg V2.Writer.Offer.accepted saw
  subst accepted
  have subscribers : registered.val = [last] := active
  obtain ⟨next, calls, kept⟩ := Publication.fanOut event registered
  rw [subscribers] at calls kept
  refine ⟨state, first, last, registered, sub, t, _, next, init, made, listed, requested, raw, big,
    good, by decide, sent, step, more, ?_, subscribers, congrArg (·.val) identity, calls, ?_, ?_⟩
  · simp [Queue.initial, Queue.offer, send, charged]
  · change last.trace.items ++ [.Send event] = _
    rw [trace]; rfl
  · simpa [V2.Publication.survivors, Publication.accepts, tokens, oneEvent] using kept

end Budget.Example

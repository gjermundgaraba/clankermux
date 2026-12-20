import BudgetStep
import Pages
import TrafficProof

open Aeneas Aeneas.Std Result V2.Writer WriterProof
namespace Budget

theorem encodedFrame (k : V2.FrameKind) (body : V2.Json) (packet : Frame)
    (issued : frame k body (bytes packet)) : Encoded packet.slice body.bytes := by
  have size := frameCharge _ _ _ issued
  simp only [bytes, List.length_map] at size
  exact ⟨by simpa [Slice.len, alloc.vec.Vec.val] using size, issued.1⟩

def outgoing (limit : Nat) (id : Int) (body : V2.Json) (reply error fallback : Frame) :=
  if body.bytes ≤ limit then reply
  else if (oversizeError id).bytes ≤ limit then error else fallback

structure Observed (limit : Nat) (id : Int) (body : V2.Json) (reply error fallback : Frame) : Prop where
  request : frame .reply body (bytes reply)
  detail : limit < body.bytes → frame .error (oversizeError id) (bytes error)
  fallbackFrame : limit < body.bytes → limit < (oversizeError id).bytes →
    frame .error (replaced limit id) (bytes fallback)

def tag (actual : Attempt entry.proto.message.Subscribed) : V2.FrameKind :=
  match actual with | .Ok _ => .reply | .Err _ => .error

theorem select (limit : Std.Usize) (id : Std.I64) (s : entry.proto.message.Subscribed)
    (body : V2.Json) (replyFrame error fallback : Frame)
    (shape : replyJson (.Reply id s) = some body)
    (observed : Observed limit.val id.val body replyFrame error fallback) :
    let observer : gate.Writer := ⟨limit, replyFrame.slice, error.slice⟩
    let chosen := outgoing limit.val id.val body replyFrame error fallback
    ∃ actual json,
      replyCall observer (.Reply id s) = ok actual ∧
      selectedBody actual = some json ∧
      disposition actual = some (V2.Writing.reply limit.val body.bytes id.val s) ∧
      frame (tag actual) json (bytes chosen) ∧
      MatchesSelection limit.val (.Reply id s) (bytes chosen) := by
  intro observer chosen
  have encoded : Encoded observer.reply body.bytes := encodedFrame _ _ _ observed.request
  have failed : limit.val < body.bytes → Encoded observer.error (oversizeError id.val).bytes :=
    fun over => encodedFrame _ _ _ (observed.detail over)
  obtain ⟨actual, called, outcome⟩ := reports observer id s encoded failed
  suffices selected : ∃ json, selectedBody actual = some json ∧
      frame (tag actual) json (bytes chosen) by
    obtain ⟨json, selected, framed⟩ := selected
    refine ⟨actual, json, called, selected, outcome, framed, observer, body, actual, json, rfl,
      shape, encoded, failed, called, selected, ?_⟩
    cases actual <;> exact framed
  rw [reply observer id s encoded failed, ok.injEq] at called
  subst actual
  by_cases fits : body.bytes ≤ limit.val
  · refine ⟨body, ?_, ?_⟩
    · simp only [observer, ite_eq_left fits, selectedBody, shape]; rfl
    · simpa [tag, observer, chosen, outgoing, fits] using observed.request
  · have over := Nat.lt_of_not_ge fits
    refine ⟨replaced limit.val id.val, ?_, ?_⟩
    · simp [observer, fits, selectedBody, Admission.error, replaced, details]
    · simp only [tag, observer, chosen, outgoing, ite_eq_right fits]
      by_cases normal : (oversizeError id.val).bytes ≤ limit.val
      · rw [ite_eq_left normal]
        have same : replaced limit.val id.val = oversizeError id.val := by
          simp [replaced, V2.Writing.detail, normal]
          rfl
        rw [same]
        exact observed.detail over
      · rw [ite_eq_right normal]
        exact observed.fallbackFrame over (Nat.lt_of_not_ge normal)

def Offered (key : Nat) (start q : Queue) (calls : List (Delta EncodedCall))
    (w : writer.Writer) (call : entry.journal.Call) (f : Frame) (rx : Outcome) :=
  ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
    let delta : Delta EncodedCall := ⟨key, (call, bytes f), accepted⟩
    let result := observed w.queued.val q.closing accepted t
    Step key w.max_frame.val call none delta ∧
    result = send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (bytes f) ∧
    Traffic key w.max_frame.val Prod.snd start (calls ++ [delta]) (q.offer result)

theorem attempted {key : Nat} {start q : Queue}
    (w : writer.Writer) (call : entry.journal.Call) (f : Frame) (rx : Outcome)
    {calls : List (Delta EncodedCall)} (traffic : Traffic key w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max)
    (selectionMatches : MatchesSelection w.max_frame.val call (bytes f)) :
    Offered key start q calls w call f rx := by
  obtain ⟨accepted, t, sent, result, more⟩ := encoded w call f rx traffic allowed count room limit
  exact ⟨accepted, t, sent, issued selectionMatches (by simp [Delta.matches]), result, more⟩

open entry.journal entry.proto.message

def problem (id : Std.I64) (msg : String) :=
  V2.Payload.errorObject (some id.val) .invalidRequest msg

def errorPacket (limit : Nat) (id : Std.I64) (msg : String) (full fallback : Frame) :=
  if (problem id msg).bytes ≤ limit then full else fallback

theorem selectError (limit : Std.Usize) (id : Std.I64) (msg : String) (full fallback : Frame)
    (raw : frame .error (problem id msg) (bytes full))
    (fallbackFrame : limit.val < (problem id msg).bytes →
      frame .error (diagnostic limit.val id.val msg) (bytes fallback)) :
    let f := errorPacket limit.val id msg full fallback
    MatchesSelection limit.val (.Reject id .InvalidRequest msg) (bytes f) ∧
      frame .error (diagnostic limit.val id.val msg) (bytes f) := by
  intro f
  let w : gate.Writer := ⟨limit, full.slice, full.slice⟩
  have encoded : Encoded w.error (problem id msg).bytes := encodedFrame _ _ _ raw
  have selected : frame .error (diagnostic limit.val id.val msg) (bytes f) := by
    unfold f errorPacket
    split
    next ok =>
      simp only [problem] at ok
      simp only [diagnostic, V2.Writing.detail, ite_eq_left ok]
      exact raw
    next large => exact fallbackFrame (Nat.lt_of_not_ge large)
  exact ⟨⟨w, _, rfl, encoded, (contexts w 0#u32 id .InvalidRequest msg encoded).2.1, selected⟩,
    selected⟩

theorem capped {n max} (cap : gate.proto.limits.cap n = ok max) :
    max.val = V2.cap n.val Std.Usize.max := by
  obtain ⟨actual, got, value⟩ := capV2 n
  change gate.proto.limits.cap n = ok actual at got
  rw [cap, ok.injEq] at got
  exact got.symm ▸ value

theorem rejected {r : Registry} {xs d s} {start q : Queue}
    (h : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (j : Writer) (id : Std.I64) (page : Page) (p : SubscribeParams) (active : Bool)
    (prior : Journal.Subscribers) (slot : prior.val.length < Std.Usize.max)
    (invalid : Journal.decision r xs active p = .invalidRequest)
    (w : writer.Writer) (cap : gate.proto.limits.cap r.config.limits.max_frame = ok w.max_frame)
    (full fallback : Frame) (rx : Outcome) {calls : List (Delta EncodedCall)}
    (traffic : Traffic j.id.val w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ next last, ∃ latest : Std.U64, latest.val = xs.length ∧
      entry.journal.request r j id p active s page prior = ok (last, active, next) ∧
      next.val = prior.val ∧ last.id = j.id ∧
      w.max_frame.val = V2.cap r.config.limits.max_frame.val Std.Usize.max ∧
      let msg := Journal.reason p active latest
      let call := Call.Reject id .InvalidRequest msg
      let f := errorPacket w.max_frame.val id msg full fallback
      let body := diagnostic w.max_frame.val id.val msg
      last.trace.items = j.trace.items ++ [call] ∧
      V2.Payload.frame .send .error body ∧
      (frame .error (problem id msg) (bytes full) →
        (w.max_frame.val < (problem id msg).bytes → frame .error body (bytes fallback)) →
        w.queued.val + f.val.length ≤ Std.Usize.max →
        frame .error body (bytes f) ∧ (bytes f).length = V2.headerLen + body.bytes ∧
        Offered last.id.val start q calls w call f rx) := by
  obtain ⟨_, latest, _, counter, serves⟩ := Journal.dispatch h bound j id p active page prior slot
  simp only [Journal.serves, invalid, Journal.firstCall, V2.Journal.Decision.install,
    V2.Journal.Decision.replay, Bool.or_false, Bool.false_eq_true, List.append_nil, ↓reduceIte] at serves
  obtain ⟨next, actual, same⟩ := serves
  refine ⟨next, _, latest, counter, actual, same, rfl, capped cap, by simp [Journal.attempts], ?_, ?_⟩
  · apply V2.Payload.errorShape
    intro i hi
    obtain rfl := Option.mem_some_iff.mp hi
    exact ⟨id.hmin, id.hmax⟩
  intro raw fallbackFrame room
  obtain ⟨selectionMatches, framed⟩ := selectError w.max_frame id _ full fallback raw fallbackFrame
  exact ⟨framed, frameCharge _ _ _ framed, attempted w _ _ rx traffic allowed count room limit selectionMatches⟩


abbrev sessionSize := V2.Pages.encoded V2.Payload.sessionObject

open V2.Payload in
theorem resultShape {limits xs d s} (h : Journal.Valid limits xs d s)
    (bound : xs.length < Std.U64.max) (p : V2.Pages.Page) :
    let cut := Journal.publicationCut limits xs
    result .send .subscribe (subscribedObject sessionObject cut (.inl p)) ↔
      ∀ item ∈ p.sessions, session.accepts .send (sessionObject item) := by
  intro cut
  have span := (Journal.refinesCut h).1
  have kept := h.minimal.1
  have low : (cut.oldest : Int) < 2^64 := by
    unfold cut
    rw [span]
    change ((d + 1 : Nat) : Int) < 2^64
    scalar_tac
  have high : (cut.latest : Int) < 2^64 := by
    unfold cut
    rw [span]
    change (xs.length : Int) < 2^64
    scalar_tac
  rw [subscribedShape]
  simp only [Sum.inl.injEq, forall_eq', low, high, and_true, pageShape]

theorem subscription {r : Registry} {xs d s} {start q : Queue}
    (h : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (j : Writer) (id : Std.I64) {view : entry.pages.Registry}
    (ready : Pages.Ready sessionSize view none) (limits : view.config.limits = r.config.limits)
    (subscribed : Bool) (prior : Journal.Subscribers) (slot : prior.val.length < Std.Usize.max)
    (w : writer.Writer) (cap : gate.proto.limits.cap r.config.limits.max_frame = ok w.max_frame)
    (reply error fallback : Frame) (rx : Outcome) {calls : List (Delta EncodedCall)}
    (traffic : Traffic j.id.val w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    let cut := Journal.publicationCut view.config.limits xs
    let page := Pages.model sessionSize view none
    let payload := V2.Payload.subscribedObject V2.Payload.sessionObject cut (.inl page)
    let body := V2.Payload.replyObject id.val payload
    let f := outgoing w.max_frame.val id.val body reply error fallback
    let kind := selectedKind w.max_frame.val body
    let chosen := selectedJson w.max_frame.val id.val body
    ∃ p next last sub,
      view.page_of view.state none = ok p ∧ Pages.page p = page ∧
      entry.journal.request r j id ⟨none, none⟩ subscribed s p prior = ok (last, true, next) ∧
      next.val = prior.val ++ (if subscribed then [] else [last]) ∧
      last.id = j.id ∧ last.remaining = j.remaining ∧ last.trace.items = j.trace.items ++ [.Reply id sub] ∧
      replyJson (.Reply id sub) = some body ∧
      body.compact = V2.Pages.payload V2.Payload.sessionObject page id.val
        (some (cut.oldest, cut.latest)) ∧
      w.max_frame.val = V2.cap r.config.limits.max_frame.val Std.Usize.max ∧
      V2.Payload.frame .send kind chosen ∧
      (V2.Payload.result .send .subscribe payload ↔ ∀ item ∈ page.sessions,
        V2.Payload.session.accepts .send (V2.Payload.sessionObject item)) ∧
      (Observed w.max_frame.val id.val body reply error fallback →
        w.queued.val + f.val.length ≤ Std.Usize.max →
        frame kind chosen (bytes f) ∧ (bytes f).length = V2.headerLen + chosen.bytes ∧
        Offered last.id.val start q calls w (.Reply id sub) f rx) := by
  rw [limits]
  intro cut page payload body f kind chosen
  obtain ⟨p, made, same⟩ := Pages.pageOf ready
  obtain ⟨next, last, sub, request, active, identity, tokens, trace, original, compact⟩ :=
    Budget.page h bound j id p subscribed prior slot
  change replyJson (.Reply id sub) =
    some (V2.Payload.replyObject id.val
      (V2.Payload.subscribedObject V2.Payload.sessionObject cut (.inl (Pages.page p)))) at original
  rw [same] at original
  refine ⟨p, next, last, sub, made, same, request, active, identity, tokens, trace, original, ?_,
    capped cap, selectedShape _ _ _, resultShape h bound _, ?_⟩
  · unfold body payload page
    rw [← same]
    exact compact
  intro frames room
  obtain ⟨_, _, _, _, _, _, selectionMatches⟩ := select w.max_frame id sub body reply error fallback original frames
  have issued := attempted w _ _ rx traffic allowed count room limit selectionMatches
  rw [identity]
  refine ⟨?_, ?_, issued⟩
  · obtain ⟨a, t, _, step, _⟩ := issued
    exact packetChoice id sub body _ step original
  · obtain ⟨a, t, _, step, _⟩ := issued
    exact replyCharge id sub body _ step original


end Budget

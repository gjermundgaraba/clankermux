import RefreshBudget
import BudgetLate

open Aeneas Aeneas.Std Result V2.Writer WriterProof entry.journal

namespace Refresh

theorem liveOffer (subscriber : Writer) (f : Frame) (w : writer.Writer) (rx : Outcome)
    {start q : Queue} {calls : List (Delta Budget.EncodedCall)}
    (traffic : Traffic subscriber.id.val w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    let selected := Publication.sent f subscriber
    ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
      accepted = (!q.closing && core.result.Result.ok? rx) ∧
      let step : Delta Budget.EncodedCall := ⟨subscriber.id.val, (.Send f, bytes f), accepted⟩
      let result := observed w.queued.val q.closing accepted t
      selected.trace.items.drop subscriber.trace.items.length = [step.value.1] ∧
      Budget.Step subscriber.id.val w.max_frame.val (.Send f) (some accepted) step ∧
      result = send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (bytes f) ∧
      Traffic subscriber.id.val w.max_frame.val Prod.snd start (calls ++ [step]) (q.offer result) := by
  obtain ⟨accepted, t, run, same, extended⟩ :=
    WriterProof.encoded w (.Send f) f rx traffic allowed count room limit
  refine ⟨accepted, t, run, ?_, ?_, ?_, same, extended⟩
  · have result := congrArg Offer.accepted same
    cases h : q.closing <;> simp [h, observed, send] at result ⊢ <;> exact result
  · simp [Publication.sent, Writer.record]
  · exact Budget.issued (bytes := bytes f) rfl (by simp [Delta.matches])

theorem offeredEvent {r : Registry} {cut xs s ws subscriber trace}
    (watch : Watching r cut xs s ws subscriber trace)
    (unique : ws.val.filter (·.id == subscriber.id) = [subscriber])
    (m : publication.Slots publication.runner.Entry)
    (encode : Publication.Encoder) (e : entry.proto.message.Event)
    (allowed : V2.Publication.allow (Publication.visible m) (Publication.project e))
    (bound : xs.length < Std.U64.max)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (w : writer.Writer) (configured : gate.proto.limits.cap r.config.limits.max_frame = ok w.max_frame)
    (rx : Outcome)
    {start q : Queue} {calls : List (Delta Budget.EncodedCall)}
    (traffic : Traffic subscriber.id.val w.max_frame.val Prod.snd start calls q)
    (possible : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (token : Publication.accepts subscriber = (!q.closing && core.result.Result.ok? rx))
    (room : ∀ n : Std.U64, n.val = xs.length + 1 →
      max (2 * r.config.limits.max_frame.val) w.queued.val +
        (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ n : Std.U64, n.val = s.seq.val + 1 ∧
      let f := encode .Event 0#u32 ⟨n, e⟩
      let issued := Publication.sent f subscriber
      let event := V2.Refresh.change ⟨n.val, Publication.project e⟩
      ∃ t next accepted out,
        Publication.publish r m encode s ws e =
          ok (some ⟨⟨n, e⟩, ws.val.map (Publication.sent f)⟩, t, next) ∧
        (ws.val.map (Publication.sent f)).filter (·.id == subscriber.id) = [issued] ∧
        w.max_frame.val = V2.cap r.config.limits.max_frame.val Std.Usize.max ∧
        w.send f q.closing rx blank = ok (accepted, out) ∧
        accepted = Publication.accepts subscriber ∧
        let step : Delta Budget.EncodedCall := ⟨subscriber.id.val, (.Send f, bytes f), accepted⟩
        Budget.Step subscriber.id.val w.max_frame.val (.Send f) (some accepted) step ∧
        Traffic subscriber.id.val w.max_frame.val Prod.snd start (calls ++ [step])
          (q.offer (observed w.queued.val q.closing accepted out)) ∧
        observed w.queued.val q.closing accepted out =
          send w.max_frame.val q.queued q.closing (core.result.Result.ok? rx) (bytes f) ∧
        next.val = (V2.Publication.survivors Publication.accepts ws.val).map (Publication.sent f) ∧
        next.val.filter (·.id == subscriber.id) = (if accepted then [issued] else []) ∧
        (accepted → Watching r cut (xs ++ [f]) t next issued (trace ++ [.event event])) := by
  obtain ⟨d, valid⟩ := watch.valid
  have retention n h := Nat.le_trans
    (Nat.add_le_add_right (Nat.le_max_left _ _) _) (room n h)
  obtain ⟨n, number, t, _, next, call, _, _, survivors⟩ :=
    Publication.commit valid m encode ws e allowed bound cap slots retention
  have atCut := number.trans (congrArg (· + 1) valid.seq.symm)
  obtain ⟨accepted, out, run, same, _, step, result, extended⟩ :=
    liveOffer subscriber (encode .Event 0#u32 ⟨n, e⟩) w rx traffic possible count
      ((Nat.add_le_add_right (Nat.le_max_right _ _) _).trans (room n number)) limit
  have agree := same.trans token.symm
  have sent (ys : List Writer) (f : Frame) :
      (ys.map (Publication.sent f)).filter (·.id == subscriber.id) =
        (ys.filter (·.id == subscriber.id)).map (Publication.sent f) := by
    rw [List.filter_map]
    rfl
  refine ⟨n, atCut, t, next, accepted, out, call, ?_, Budget.capped configured,
    run, agree, step, extended, result, survivors, ?_, ?_⟩
  · rw [sent, unique]; rfl
  · have selected := congrArg (List.filter Publication.accepts) unique
    rw [survivors, sent, V2.Publication.survivors]
    have same : (ws.val.filter Publication.accepts).filter (·.id == subscriber.id) =
        [subscriber].filter Publication.accepts := by
      rw [← selected]
      simp [List.filter_filter, Bool.and_comm]
    rw [same, agree]
    cases h : Publication.accepts subscriber <;> simp [h]
  · intro yes
    obtain ⟨n', seq, t', next', published, _, _, _, continued⟩ :=
      publish watch m encode e allowed (agree.symm.trans yes) bound cap slots retention
    obtain rfl := UScalar.eq_of_val_eq (seq.trans atCut.symm)
    obtain ⟨_, rfl, rfl⟩ := (show _ ∧ _ ∧ _ from
      (Prod.mk.inj (ok_injective (call.symm.trans published))).imp_right Prod.mk.inj)
    exact continued

namespace Example

open Budget Budget.Example

def bellBody : V2.Json := .obj [("seq", .int 1), ("event", .str "bell"), ("id", .str "a")]

private theorem length : bellBody.bytes = 33 := by
  simp [bellBody, V2.Json.bytes, V2.Json.compact, V2.Json.quoted, V2.Json.escaped]
  decide +kernel

def bell := packet .event bellBody (by rw [length]; decide)

private theorem frames :
    (bytes failure).length = 78 ∧ (bytes bell).length = 43 ∧
    frame .event bellBody (bytes bell) ∧ V2.Payload.event.accepts .send bellBody := by
  have error := (shape .error (oversizeError id.val) (by rw [lengths.2.1]; decide)).1
  have event := (shape .event bellBody (by rw [length]; decide)).1
  refine ⟨?_, ?_, event, ?_⟩
  · rw [Budget.Example.failure, frameCharge _ _ _ error, lengths.2.1]; rfl
  · rw [bell, frameCharge _ _ _ event, length]; rfl
  · decide +kernel

private def afterError := Queue.initial.offer (send 1024 0 false true (bytes failure))

private theorem queued : afterError.queued = 78 ∧ afterError.closing = false ∧
    afterError.receiverClosed = false := by
  simp [afterError, Queue.initial, Queue.offer, send, overLimit, highWater, frames.1]

theorem receiverAfterError (accept : Bool) (m : publication.Slots publication.runner.Entry)
    (encode : Publication.Encoder)
    (wire : encode .Event 0#u32 ⟨1#u64, .Bell "a"⟩ = bell) :
    let replyWriter : writer.Writer := ⟨1024#usize, 0#usize⟩
    let eventWriter : writer.Writer := ⟨1024#usize, 78#usize⟩
    let recipient := if accept then oneEvent else viewer
    let rx : Outcome := if accept then .Ok () else .Err ()
    ∃ state first last registered sub err t next offered q,
      entry.journal.init = ok state ∧ limited.page_of limited.state none = ok first ∧
      Pages.page first = firstPage ∧
      entry.journal.request firstRequest recipient id ⟨none, none⟩ false state first empty =
        ok (last, true, registered) ∧
      replyJson (.Reply id sub) = some fullBody ∧ 1024 < fullBody.bytes ∧
      frame .error (oversizeError id.val) (bytes failure) ∧
      replyWriter.send failure false (.Ok ()) blank = ok (true, err) ∧
      registered.val = [last] ∧ last.id.val = 7 ∧ Publication.accepts last = accept ∧
      Publication.publish firstRequest m encode state registered (.Bell "a") =
        ok (some ⟨⟨1#u64, .Bell "a"⟩, [Publication.sent bell last]⟩, t, next) ∧
      (Publication.sent bell last).trace.items = [.Reply id sub, .Send bell] ∧
      next.val = (if accept then [Publication.sent bell last] else []) ∧
      frame .event bellBody (bytes bell) ∧ V2.Payload.event.accepts .send bellBody ∧
      eventWriter.send bell false rx blank = ok (accept, offered) ∧
      let rejected : Delta EncodedCall := ⟨7, (.Reply id sub, bytes failure), true⟩
      let attempt : Delta EncodedCall := ⟨7, (.Send bell, bytes bell), accept⟩
      Budget.Step 7 1024 (.Reply id sub) none rejected ∧
      Budget.Step 7 1024 (.Send bell) (some accept) attempt ∧
      Traffic 7 1024 Prod.snd .initial [rejected, attempt] q ∧
      q.pending = ⟨bytes failure, false⟩ :: (if accept then [⟨bytes bell, false⟩] else []) ∧
      q.queued = 121 := by
  intro replyWriter eventWriter recipient rx
  obtain ⟨state, init, valid⟩ := Journal.initial firstRequest.config.limits
  have cap : gate.proto.limits.cap firstRequest.config.limits.max_frame = ok replyWriter.max_frame :=
    capFromBytes rfl
  have bound : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  have high : highWater + 4 * replyWriter.max_frame.val ≤ Std.Usize.max := by
    change 262144 + 4 * 1024 ≤ Std.Usize.max; scalar_tac
  let before := packet .reply fullBody (by rw [fullLength]; decide)
  obtain ⟨first, registered, last, sub, made, page, invoke, added, key, tokens, unique, trace,
    raw, _, watch, _, _, offer⟩ :=
    offeredPage (start := .initial) (r := firstRequest) valid bound recipient id compactReady.1
      rfl empty (by simp [empty]; scalar_tac) replyWriter cap before failure failure (.Ok ())
      .empty rfl rfl high
  rw [compactReady.2] at page raw offer
  have big : 1024 < fullBody.bytes := by rw [fullLength]; decide
  have small : (oversizeError id.val).bytes ≤ 1024 := by rw [lengths.2.1]; decide
  have selected : frame .error (oversizeError id.val) (bytes failure) :=
    (shape .error _ (by rw [lengths.2.1]; decide)).1
  have encoding : Observed 1024 id.val fullBody before failure failure :=
    ⟨(shape .reply _ (by rw [fullLength]; decide)).1, fun _ => selected,
      fun _ h => False.elim (Nat.not_lt_of_ge small h)⟩
  have chosen : outgoing replyWriter.max_frame.val id.val fullBody before failure failure = failure := by
    change outgoing 1024 _ _ _ _ _ = _
    rw [outgoing, ite_eq_right (Nat.not_le.mpr big), ite_eq_left small]
  obtain ⟨_, _, ⟨a, err, rejected, step, same, start⟩, _⟩ := offer encoding (by
    change replyWriter.queued.val + (outgoing replyWriter.max_frame.val id.val fullBody before failure failure).val.length ≤ _
    have size : failure.val.length = 78 := by simpa [bytes] using frames.1
    rw [chosen, size]; change 0 + 78 ≤ Std.Usize.max; scalar_tac)
  have decision : outgoing replyWriter.max_frame.val id.val
      (V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
        (Journal.publicationCut limited.config.limits []) (.inl firstPage)))
      before failure failure = failure := chosen
  rw [decision] at rejected step same start
  rw [same] at start
  have yes : a = true := congrArg Offer.accepted same
  subst a
  have token : Publication.accepts last = accept := by
    unfold Publication.accepts
    rw [tokens]
    cases accept <;> rfl
  have receives : core.result.Result.ok? rx = accept := by cases accept <;> rfl
  have size : bell.val.length = 43 := by simpa [bytes] using frames.2.1
  obtain ⟨n, seq, t, next, accepted, offered, published, _, _, run, agrees, hit, log, result, kept, _, _⟩ :=
    offeredEvent (q := afterError) watch (unique rfl) m encode (.Bell "a") rfl bound
      (by change 2 * 1024 ≤ Std.U64.max; scalar_tac)
      (by change 3 < Std.Usize.max; scalar_tac) eventWriter cap rx start
      (by simp [Queue.allowsTx, queued.2.2]) queued.1.symm (by rw [token, queued.2.1, receives]; rfl)
      (by
        intro n h
        rw [UScalar.eq_of_val_eq (show n.val = (1#u64).val from h), wire, size]
        change max (2 * 1024) 78 + 43 ≤ Std.Usize.max
        scalar_tac) high
  have number : n = 1#u64 := UScalar.eq_of_val_eq (seq.trans (congrArg (· + 1) valid.seq))
  have identity : last.id.val = 7 := by rw [key]; cases accept <;> rfl
  have installed : registered.val = [last] := added
  rw [token] at agrees
  subst accepted
  rw [number, wire] at published run hit log result kept
  rw [installed] at published kept
  rw [identity] at hit log step
  rw [result, receives, queued.2.1, queued.1] at log
  rw [queued.2.1] at run
  refine ⟨state, first, last, registered, sub, err, t, next, offered, _, init, made, page, invoke,
    raw, big, selected, rejected, installed, identity, token, published, ?_, ?_,
    frames.2.2.1, frames.2.2.2, run, step, hit, log, ?_, ?_⟩
  · change last.trace.items ++ [.Send bell] = _
    rw [trace]
    cases accept <;> rfl
  · rw [kept]
    cases accept <;> simp [V2.Publication.survivors, token]
  · cases accept <;> rfl
  · change 78 + (bytes bell).length = 121
    rw [frames.2.1]

theorem afterSubstitution (m : publication.Slots publication.runner.Entry)
    (encode : Publication.Encoder)
    (wire : encode .Event 0#u32 ⟨1#u64, .Bell "a"⟩ = bell) :
    let replyWriter : writer.Writer := ⟨1024#usize, 0#usize⟩
    let eventWriter : writer.Writer := ⟨1024#usize, 78#usize⟩
    ∃ state first last registered sub err t next offered q,
      entry.journal.init = ok state ∧ limited.page_of limited.state none = ok first ∧
      Pages.page first = firstPage ∧
      entry.journal.request firstRequest oneEvent id ⟨none, none⟩ false state first empty =
        ok (last, true, registered) ∧
      replyJson (.Reply id sub) = some fullBody ∧ 1024 < fullBody.bytes ∧
      frame .error (oversizeError id.val) (bytes failure) ∧
      replyWriter.send failure false (.Ok ()) blank = ok (true, err) ∧
      registered.val = [last] ∧ last.id.val = 7 ∧ Publication.accepts last ∧
      Publication.publish firstRequest m encode state registered (.Bell "a") =
        ok (some ⟨⟨1#u64, .Bell "a"⟩, [Publication.sent bell last]⟩, t, next) ∧
      (Publication.sent bell last).trace.items = [.Reply id sub, .Send bell] ∧
      next.val = [Publication.sent bell last] ∧
      frame .event bellBody (bytes bell) ∧ V2.Payload.event.accepts .send bellBody ∧
      eventWriter.send bell false (.Ok ()) blank = ok (true, offered) ∧
      let rejected : Delta EncodedCall := ⟨7, (.Reply id sub, bytes failure), true⟩
      let accepted : Delta EncodedCall := ⟨7, (.Send bell, bytes bell), true⟩
      Budget.Step 7 1024 (.Reply id sub) none rejected ∧
      Budget.Step 7 1024 (.Send bell) (some true) accepted ∧
      Traffic 7 1024 Prod.snd .initial [rejected, accepted] q ∧
      q.pending = [⟨bytes failure, false⟩, ⟨bytes bell, false⟩] ∧ q.queued = 121 := by
  exact receiverAfterError true m encode wire

end Example
end Refresh

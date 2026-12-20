import Refresh
import SessionSender
import BudgetTraffic

open Aeneas Aeneas.Std Result V2.Writer WriterProof
open entry.journal Budget

namespace Refresh

theorem offeredPage {r : Registry} {xs d s} {start q : Queue}
    (h : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (j : Writer) (id : Std.I64) {view : entry.pages.Registry}
    (ready : Pages.Ready sessionSize view none) (limits : view.config.limits = r.config.limits)
    (prior : Journal.Subscribers) (slot : prior.val.length < Std.Usize.max)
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
      entry.journal.request r j id ⟨none, none⟩ false s p prior = ok (last, true, next) ∧
      next.val = prior.val ++ [last] ∧ last.id = j.id ∧ last.remaining = j.remaining ∧
      (prior.val.filter (·.id == j.id) = [] → next.val.filter (·.id == last.id) = [last]) ∧
      last.trace.items = j.trace.items ++ [.Reply id sub] ∧
      replyJson (.Reply id sub) = some body ∧
      read r.incarnation sub = V2.Refresh.subscription r.incarnation cut (.inl page) ∧
      Watching r cut.latest xs s next last [.subscribe (read r.incarnation sub)] ∧
      V2.Payload.result .send .subscribe payload ∧ V2.Payload.frame .send kind chosen ∧
      (Observed w.max_frame.val id.val body reply error fallback →
        w.queued.val + f.val.length ≤ Std.Usize.max →
        frame kind chosen (bytes f) ∧ (bytes f).length = V2.headerLen + chosen.bytes ∧
        Offered last.id.val start q calls w (.Reply id sub) f rx ∧
        ∃ accepted t, w.send f q.closing rx blank = ok (accepted, t) ∧
          (accepted ∧ kind = .reply ↔ q.closing = false ∧ core.result.Result.ok? rx ∧
            body.bytes ≤ w.max_frame.val)) := by
  intro cut page payload body f kind chosen
  obtain ⟨p, next, last, sub, made, same, invoked, installed, key, tokens, trace, raw, _, _,
      packet, shape, offer⟩ :=
    Budget.subscription h bound j id ready limits false prior slot w cap reply error fallback rx
      traffic allowed count limit
  obtain ⟨p', o, l, last', next', made', _, invoked', trace', _, _, _, value, watch⟩ :=
    beginPage ready limits.symm h bound j id slot
  rw [made] at made'
  obtain rfl := ok_injective made'
  rw [invoked] at invoked'
  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (ok_injective invoked') |>.imp_right Prod.mk.inj
  rw [trace] at trace'
  have eq : sub = ⟨some p.sessions, p.next, o, l, none⟩ := by simpa using trace'
  have readBack : read r.incarnation sub = V2.Refresh.subscription r.incarnation cut (.inl page) := by
    rw [eq]
    unfold cut
    rw [limits]
    exact Option.some.inj value
  refine ⟨p, next, last, sub, made, same, invoked, installed, key, tokens, ?_, trace, raw, readBack, ?_, ?_, packet, ?_⟩
  · intro fresh
    simp [installed, key, fresh]
  · rw [readBack]
    unfold cut
    rw [limits]
    exact watch
  · apply shape.mpr
    rw [← same]
    simp only [Pages.page, List.mem_map]
    rintro _ ⟨item, _, rfl⟩
    exact Pages.sender item
  intro observed room
  obtain ⟨sent, charge, result⟩ := offer observed room
  refine ⟨sent, charge, result, ?_⟩
  obtain ⟨accepted, t, run, _, agrees, _⟩ := result
  refine ⟨accepted, t, run, ?_⟩
  have success := congrArg Offer.accepted agrees
  cases closes : q.closing <;>
    simp [WriterProof.observed, V2.Writer.send, closes, kind, selectedKind] at success ⊢ <;>
    simp [success]

end Refresh

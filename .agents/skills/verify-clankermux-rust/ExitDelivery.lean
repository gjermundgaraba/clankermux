import ExitSchedule
import Restore

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication Publication.Trace ExitBatch V2.ExitOrder
open V2.Publication (publications Numbered)

namespace ExitSchedule

theorem winner {id launched expected stage tickets xs}
    (schedule : Schedule id launched expected stage tickets .listed xs)
    {gate : Key} (admitted : gate ∈ tickets) (state : lifecycle.State)
    (size : id.toByteArray.size ≤ Std.U32.max)
    (h lock : Std.U64) (found : terminal (slots state id) = some h)
    (busy : Bool) (edges events)
    (call : empty.withdraw id gate (some h) lock busy = ok (edges, events))
    (mutex : Exclusion stage edges) (start : Nat) :
    Prior id launched ((publications start (xs.map observe)).map Numbered.event) ∧
    Schedule id launched expected stage tickets .taken xs ∧
    events.items = [.SessionRemoved id] ∧
    ∃ next, lifecycle.retire state (toStr id size) = ok (some h, next) ∧
      visible (slots next) id = false ∧
      lifecycle.remove_now state id [] = ok (next,
        [.Mark h true, .Close h .Removed, .Wake h, .Erase id, .SessionRemoved id]) := by
  obtain ⟨pending, run⟩ := refine schedule
  have free := exclusion pending admitted call mutex
  have done := beforeTake run (by simp [cut, List.ne_nil_of_mem admitted]) free start
  obtain ⟨next, take, hidden, actions, removal⟩ := ExitBatch.retire state id size gate lock busy
  rw [found] at take actions removal
  refine ⟨done, schedule.take admitted found (by rw [found]; exact call) mutex,
    ?_, next, take, hidden, removal⟩
  cases ok_injective (call.symm.trans actions)
  rfl

theorem delivery {id launched expected stage tickets place past offers}
    (history : Schedule id launched expected stage tickets place (past ++ offers))
    {r : journal.Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (encode : Encoder) (ws : Journal.Subscribers)
    (start : Nat) (prior : List Receipt) (base : start ≤ xs.length)
    (earlier : prior.map numbered = publications start (past.map observe))
    (frames : prior.map (frame encode) = xs.drop start)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : Fits r encode xs.length offers) :
    ∃ receipts t next k,
      run r encode s ws offers = ok (receipts, t, next) ∧
      FanOut encode ws.val receipts next.val ∧
      let all := xs ++ receipts.map (frame encode)
      Journal.Valid r.config.limits all k t ∧
      Journal.publicationCut r.config.limits all = ⟨k + 1, xs.length + receipts.length⟩ ∧
      t.retained.items.map Prod.snd = all.drop k ∧
      (prior ++ receipts).map (frame encode) = all.drop start ∧
      let sent := (prior ++ receipts).map numbered
      sent.map Numbered.seq = List.range' (start + 1) sent.length ∧
      Contract id launched (sent.map Numbered.event) ∧
      (∀ v, V2.Publication.Event.sessionExited v ∈ sent.map Numbered.event →
        v.id = id → expected.map Pages.project = some v) ∧
      ∀ before after, sent.map Numbered.event = before ++ .sessionRemoved id :: after →
        ∀ v : V2.Refresh.View,
          ((.sessionRemoved id :: after : List V2.Publication.Event).foldl
            (fun w e => V2.Refresh.apply w (V2.Refresh.mutation e)) v) id = none := by
  obtain ⟨rs, t, next, k, call, numbers, same, sent, state, cursor, kept⟩ :=
    segment valid encode ws past offers start prior base earlier frames cap slots room
  refine ⟨rs, t, next, k, call, sent, state, cursor, kept, same, ?_⟩
  dsimp only
  rw [numbers]
  obtain ⟨seq, safe⟩ := order (refine history).2 start
  exact ⟨seq, safe, fun _ => payload history start, fun _ _ eq => absent safe eq⟩

open restoring V2.Restore in
theorem startup (result : Result restoring.Registry) (cfg : restoring.Config)
    (saved : Saved) (post : Post) (view : V2.Session)
    (installed : Restore.effect result cfg (actions saved (Restore.limits cfg.limits) post view)) :
    ∃ after t rest, result = ok after ∧
      after.actions.val = .Insert saved.session.id (.Standalone t) :: rest ∧
      (do let x ← t.status; ok (Restore.status x)) =
        ok (if saved.session.exitedAt.isSome then .exited else .restored) ∧
      Schedule saved.session.id false none .loaded [] .listed [] ∧ Stage.loaded.key = none := by
  obtain ⟨a, t, rest, call, insert, _, _, status, _⟩ := Restore.observed result cfg saved post view installed
  exact ⟨a, t, rest, call, insert, status, .loaded rfl, rfl⟩

theorem contenders (s : ExitBatch.Snapshot) (status : s.status = .Exited) (value : s.exit.isSome)
    (size : s.id.toByteArray.size ≤ Std.U32.max) (key lock h : Std.U64)
    (state : lifecycle.State) (found : terminal (slots state s.id) = some h) (busy : Bool) :
    let now := some key
    let tr := sectionEdges key (V2.Publication.removeOnExit (Pages.project s))
    let stage := Stage.publishing now tr [.SessionExited s]
    let finalStage := Stage.finished now (V2.Publication.removeOnExit (Pages.project s))
    let offers : List Publication.Trace.Offer := [(slots state, .SessionExited s)]
    let actions := retirementEdges now (some h) lock busy
    Schedule s.id true (some s) stage [now, now] .listed [] ∧
      ¬ Exclusion stage actions ∧
      ∃ next, lifecycle.retire state (toStr s.id size) = ok (some h, next) ∧
        Schedule s.id true (some s) finalStage [now, now] .removed
          (offers ++ [(slots next, proto.message.Event.SessionRemoved s.id)]) ∧
        ∀ start, publications start ((offers ++ [(slots next, proto.message.Event.SessionRemoved s.id)]).map observe) =
          [⟨start + 1, .sessionExited (Pages.project s)⟩, ⟨start + 2, .sessionRemoved s.id⟩] := by
  intro now tr stage finalStage offers actions
  let b := Batch.mk key (alloc.vec.Vec.new ExitBatch.Event) s
  have obs : Observed s.id b := ⟨rfl, status, value, by intro e h; exact (List.not_mem_nil (a := e) h).elim⟩
  have initial : Schedule s.id true (some s) .running [] .listed [] := .start rfl
  have pending : Schedule s.id true (some s) stage [] .listed [] := initial.install obs rfl (critical _ _ _ _)
  obtain ⟨marked, out, defer, _, cloned, direct, expiry⟩ :=
    AttachmentEnd.contenders (toStr s.id size) key
  have request : Schedule s.id true (some s) stage [now] .listed [] :=
    pending.request (decodeStr_toStr _ _) defer (by simp [stage, Stage.phase]) rfl
      (.inr ⟨_, rfl, expiry⟩)
  have both : Schedule s.id true (some s) stage [now, now] .listed [] :=
    request.request (decodeStr_toStr _ _) direct (by simp [stage, Stage.phase]) cloned (.inl rfl)
  have sent : Schedule s.id true (some s) finalStage [now, now] .listed offers := both.finish (slots state)
  have work := withdraw empty s.id now (some h) lock busy
  obtain ⟨_, taken, _, next, retire, _⟩ :=
    winner sent (gate := now) (by simp) state size h lock found busy _ _ work trivial 0
  refine ⟨both, ?_, next, retire, taken.removed (slots next), fun _ => rfl⟩
  intro mutex
  exact exclusion (refine both).1 (by simp) work mutex rfl

end ExitSchedule

import Conn
import PagesDispatch
import PublicationRetirement
import V2.Refresh

open Aeneas Aeneas.Std Result entry entry.journal
open V2.Refresh

namespace Refresh

def greeting (r : Registry) (version : String) : gate.Registry :=
  let l := r.config.limits
  ⟨⟨version, ⟨l.max_frame, l.control_body, l.ring, l.input_queue, l.scrollback,
    l.continuation, l.label, l.text, l.markers, l.records, l.commands,
    l.page, l.hello_timeout, l.remove_grace, l.events, l.attachments⟩⟩, r.incarnation⟩

def read (epoch : String) (x : proto.message.Subscribed) : V2.Refresh.Subscription :=
  ⟨epoch, x.latest.val, x.sessions.map (fun v => v.val.map Pages.project), x.next, x.gap.getD false⟩

def response (epoch : String) : Call → Option V2.Refresh.Subscription
  | .Reply _ x => some (read epoch x)
  | _ => none

theorem eventFields (n : proto.message.Numbered) :
    change ⟨n.seq.val, Publication.project n.event⟩ = ⟨n.seq.val, match n.event with
      | .SessionCreated item | .SessionChanged item | .SessionExited item =>
        .upsert (Pages.project item)
      | .SessionRemoved key => .remove key
      | _ => .other⟩ := by
  cases n.event <;> rfl

theorem epoch {r : Registry} {xs d s}
    (valid : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (access : gate.Access) (bs : Admission.small (Admission.authority access).scope)
    (version engine : String) (length : engine.toByteArray.size ≤ Std.U32.max)
    (hello : gate.proto.message.Hello) (v : hello.version.val = V2.protocolVersion)
    (w : Writer) (id : Std.I64) (p : proto.message.SubscribeParams) (page : proto.message.Page)
    (prior : Journal.Subscribers) (room : prior.val.length < Std.Usize.max) :
    ∃ c reply o l,
      gate.Connection.start access (greeting r version) = ok c ∧
      gate.Connection.impl.hello c
        (Rendezvous.rawInput (some (V2.Payload.helloObject (Rendezvous.hello hello))))
        (.Ok hello) (toStr engine length) = ok (.Ok (.Welcome, 0#u32, reply), {c with hello := some hello}) ∧
      reply.incarnation = r.incarnation ∧ c.subscribed = false ∧
      let cut := Journal.publicationCut r.config.limits xs
      let choice := V2.Journal.subscribe cut reply.incarnation false (p.after.map (·.val)) p.incarnation
      o.val = cut.oldest ∧ l.val = cut.latest ∧
      Journal.serves r s xs w id p c.subscribed page prior o l choice ∧
      response reply.incarnation (Journal.firstCall id p false o l page choice) =
        first reply.incarnation cut (Pages.page page) choice := by
  obtain ⟨c, start, _, auth, registry, once, _⟩ := Rendezvous.initial access (greeting r version)
  obtain ⟨_, reply, called, same⟩ :=
    Rendezvous.welcome c hello v engine length (by rw [auth]; exact bs)
  have epoch : reply.incarnation = r.incarnation := by
    have key := congrArg V2.Connection.Welcome.incarnation same
    change reply.incarnation = c.registry.incarnation at key
    rw [registry] at key
    exact key
  obtain ⟨o, l, oldest, latest, run⟩ := Journal.dispatch valid bound w id p false page prior room
  refine ⟨c, reply, o, l, start, called, epoch, once, ?_⟩
  rw [epoch, once]
  refine ⟨oldest, latest, run, ?_⟩
  generalize V2.Journal.subscribe _ _ _ _ _ = choice
  cases choice <;> simp [response, first, body, Journal.firstCall, Journal.replyFor, read, subscription,
    Pages.page, latest, Journal.publicationCut, V2.Journal.cut]

structure Watching (r : Registry) (start : Nat) (xs : List Journal.Frame) (s : State)
    (ws : Journal.Subscribers) (w : Writer) (trace : List Step) : Prop where
  valid : ∃ d, Journal.Valid r.config.limits xs d s
  member : w ∈ ws.val
  order : Ordered r.incarnation start trace
  latest : s.seq.val = start + (trace.filterMap sequence).length

variable {r : Registry} {start : Nat} {xs : List Journal.Frame} {s : State}
  {ws : Journal.Subscribers} {w : Writer} {trace : List Step}

theorem beginPage {size snapshot} (ready : Pages.Ready size snapshot none)
    (limits : r.config.limits = snapshot.config.limits)
    {d} (valid : Journal.Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (writer : Writer) (id : Std.I64)
    (room : ws.val.length < Std.Usize.max) :
    let cut := Journal.publicationCut r.config.limits xs
    let reply := subscription r.incarnation cut (.inl (Pages.model size snapshot none))
    ∃ p o l last next,
      pages.Registry.page_of snapshot snapshot.state none = ok p ∧ Pages.page p = Pages.model size snapshot none ∧
      journal.request r writer id ⟨none, none⟩ false s p ws = ok (last, true, next) ∧
      last.trace.items = writer.trace.items ++ [.Reply id ⟨some p.sessions, p.next, o, l, none⟩] ∧
      last.id = writer.id ∧ last.remaining = writer.remaining ∧ next.val = ws.val ++ [last] ∧
      response r.incarnation (.Reply id ⟨some p.sessions, p.next, o, l, none⟩) = some reply ∧
      Watching r reply.latest xs s next last [.subscribe reply] := by
  obtain ⟨p, o, l, run, model, _, latest, next, call, saved⟩ :=
    Pages.subscribe ready limits valid bound writer id false ws room
  simp only [V2.Journal.Decision.replay, Journal.complete, V2.Journal.Decision.install,
    List.length_nil, Nat.zero_le, decide_true, Bool.not_false, Bool.and_true, Bool.false_or] at call saved
  intro cut reply
  refine ⟨p, o, l, _, next, run, model, call, ?_, rfl, rfl, saved, ?_, ⟨⟨_, valid⟩, ?_, ?_, ?_⟩⟩
  · simp [Journal.attempts, Journal.firstCall, Journal.replyFor]
  · rw [show reply = subscription r.incarnation cut (.inl (Pages.page p)) by rw [model]]
    simp [response, read, subscription, Pages.page, latest, cut, Journal.publicationCut, V2.Journal.cut]
  · rw [saved]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩
  · exact valid.seq

theorem beginCursor {d} (valid : Journal.Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (writer : Writer) (id : Std.I64)
    (room : ws.val.length < Std.Usize.max) (previous : String) (after : Std.U64)
    (current : previous = r.incarnation → after.val ≤ xs.length)
    (page : proto.message.Page)
    (complete : Journal.complete writer
      ((Journal.decision r xs false ⟨some after, some previous⟩).replay xs)) :
    let request : proto.message.SubscribeParams := ⟨some after, some previous⟩
    let cut := Journal.publicationCut r.config.limits xs
    let gap := decide (previous ≠ r.incarnation ∨ after.val + 1 < cut.oldest)
    ∃ o l last next,
      o.val = cut.oldest ∧ l.val = cut.latest ∧
      journal.request r writer id request false s page ws = ok (last, true, next) ∧
      last.id = writer.id ∧ next.val = ws.val ++ [last] ∧
      last.trace.items = writer.trace.items ++ [.Reply id ⟨none, none, o, l, some gap⟩] ++
        (if gap then [] else xs.drop after.val).map Call.Send ∧
      last.remaining.items = writer.remaining.items.drop (if gap then 0 else xs.length - after.val) ∧
      Watching r cut.latest xs s next last [] := by
  intro request cut gap
  let chosen := Journal.decision r xs false request
  change Journal.complete writer (chosen.replay xs) = true at complete
  have cases : chosen = if gap then .gap else .resume after.val := by
    by_cases same : previous = r.incarnation
    · simp only [chosen, request, Journal.decision, Option.map, V2.Journal.subscribe,
        Bool.false_eq_true, ↓reduceIte, same, ne_eq, not_true_eq_false]
      change (if cut.latest < _ then _ else if _ then _ else _) = _
      simp [gap, same, cut, Journal.publicationCut, V2.Journal.cut, Nat.not_lt.mpr (current same)]
    · simp [gap, chosen, request, Journal.decision, V2.Journal.subscribe, same]
  obtain ⟨o, l, ho, hl, next, call, saved⟩ :=
    Journal.dispatch valid bound writer id request false page ws room
  unfold chosen at cases complete
  rw [cases] at call saved complete
  cases eq : gap <;>
    simp only [eq, Bool.false_eq_true, ↓reduceIte, V2.Journal.Decision.replay] at call saved complete ⊢ <;>
    simp only [complete, V2.Journal.Decision.install, Bool.not_false, Bool.and_true, Bool.false_or,
      ↓reduceIte] at call saved <;>
    refine ⟨o, l, _, next, ho, hl, call, rfl, saved, ?_, ?_, ⟨⟨_, valid⟩, ?_, trivial, valid.seq⟩⟩
  all_goals first
    | rw [saved]; exact List.mem_append_right _ (List.mem_singleton_self _)
    | solve | simp [Journal.attempts]
    | simp only [Journal.complete, decide_eq_true_eq] at complete
      simp [Journal.attempts, Journal.firstCall, Journal.replyFor, List.take_of_length_le (Nat.le.step complete)]

theorem refreshPage (watch : Watching r start xs s ws w trace)
    {size snapshot} (ready : Pages.Ready size snapshot none) (limits : r.config.limits = snapshot.config.limits)
    (bound : xs.length < Std.U64.max) (writer : Writer) (sameWriter : writer.id = w.id)
    (id : Std.I64) (room : ws.val.length < Std.Usize.max) :
    let cut := Journal.publicationCut r.config.limits xs
    let reply := subscription r.incarnation cut (.inl (Pages.model size snapshot none))
    ∃ p o l last,
      pages.Registry.page_of snapshot snapshot.state none = ok p ∧ Pages.page p = Pages.model size snapshot none ∧
      journal.request r writer id ⟨none, none⟩ true s p ws = ok (last, true, ws) ∧
      last.trace.items = writer.trace.items ++ [.Reply id ⟨some p.sessions, p.next, o, l, none⟩] ∧
      last.id = w.id ∧ last.remaining = writer.remaining ∧
      response r.incarnation (.Reply id ⟨some p.sessions, p.next, o, l, none⟩) = some reply ∧
      Watching r start xs s ws w (trace ++ [.subscribe reply]) := by
  obtain ⟨_, valid⟩ := watch.valid
  obtain ⟨p, o, l, made, model, _, latest, next, call, saved⟩ :=
    Pages.subscribe ready limits valid bound writer id true ws room
  have kept : next = ws := by
    apply alloc.vec.Vec.ext
    simpa [V2.Journal.Decision.install] using saved
  subst next
  intro cut reply
  have atCut : reply.latest = start + (trace.filterMap V2.Refresh.sequence).length :=
    valid.seq.symm.trans watch.latest
  refine ⟨p, o, l, _, made, model, call, ?_, sameWriter, rfl, ?_,
    watch.valid, watch.member, boundary.mpr ⟨watch.order, ?_⟩, ?_⟩
  · simp [V2.Journal.Decision.replay, Journal.attempts, Journal.firstCall, Journal.replyFor]
  · rw [show reply = subscription r.incarnation cut (.inl (Pages.page p)) by rw [model]]
    simp [response, read, subscription, Pages.page, latest, cut, Journal.publicationCut, V2.Journal.cut]
  · exact ⟨⟨rfl, atCut, rfl, rfl⟩, trivial⟩
  · simpa [List.filterMap_cons, V2.Refresh.sequence] using watch.latest

theorem relist (watch : Watching r start xs s ws w trace)
    {size snapshot after} (ready : Pages.Ready size snapshot after)
    (limits : r.config.limits = snapshot.config.limits)
    (writer : pages.Writer) (id : Std.I64) :
    ∃ p, pages.dispatch snapshot writer id (.List ⟨after⟩) =
        ok (.Ok (), Pages.trace writer [.Page id p]) ∧
      Pages.page p = Pages.model size snapshot after ∧
      let reply := listed after (Journal.publicationCut snapshot.config.limits xs) (Pages.page p)
      reply.latest = s.seq.val ∧ Watching r start xs s ws w (trace ++ [.list reply]) := by
  obtain ⟨p, call, same⟩ := Pages.list ready writer id
  obtain ⟨d, valid⟩ := watch.valid
  refine ⟨p, call, same, ?_⟩
  rw [← limits]
  intro reply
  have cut : reply.latest = s.seq.val := valid.seq.symm
  refine ⟨cut, watch.valid, watch.member, boundary.mpr ⟨watch.order, ?_⟩, ?_⟩
  · exact ⟨cut.trans watch.latest, trivial⟩
  · simpa [List.filterMap_cons, V2.Refresh.sequence] using watch.latest

theorem publish (watch : Watching r start xs s ws w trace)
    (m : journal.publication.Slots journal.publication.runner.Entry)
    (encode : Publication.Encoder) (e : proto.message.Event)
    (allowed : V2.Publication.allow (Publication.visible m) (Publication.project e))
    (accepts : Publication.accepts w)
    (bound : xs.length < Std.U64.max)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : ∀ n : Std.U64, n.val = xs.length + 1 →
      2 * r.config.limits.max_frame.val + (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max) :
    ∃ n : Std.U64, n.val = s.seq.val + 1 ∧
      let bytes := encode .Event 0#u32 ⟨n, e⟩
      let sent := Publication.sent bytes
      let event := change ⟨n.val, Publication.project e⟩
      ∃ t next,
        Publication.publish r m encode s ws e = ok (some ⟨⟨n, e⟩, ws.val.map sent⟩, t, next) ∧
        next.val = (V2.Publication.survivors Publication.accepts ws.val).map sent ∧
        (sent w).id = w.id ∧ (sent w).trace.items = w.trace.items ++ [.Send bytes] ∧
        Watching r start (xs ++ [bytes]) t next (sent w) (trace ++ [.event event]) := by
  obtain ⟨d, valid⟩ := watch.valid
  obtain ⟨n, number, t, k, next, call, post, seq, visible⟩ :=
    Publication.commit valid m encode ws e allowed bound cap slots room
  have atCut := number.trans (congrArg (· + 1) valid.seq.symm)
  refine ⟨n, atCut, t, next, call, visible, rfl, rfl, ⟨_, post⟩, ?_, boundary.mpr ⟨watch.order, ?_⟩, ?_⟩
  · rw [visible]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨watch.member, accepts⟩)
  · exact ⟨atCut.trans (congrArg (· + 1) watch.latest), trivial⟩
  · simp [seq, atCut, watch.latest, V2.Refresh.sequence, Nat.add_assoc]

theorem replayRefused {d} (valid : Journal.Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max)
    (room : ws.val.length < Std.Usize.max) (after : Std.U64)
    (kept : d ≤ after.val) (refused : w.remaining.items.length < (xs.drop after.val).length)
    (id : Std.I64) (page : proto.message.Page) :
    let request : proto.message.SubscribeParams := ⟨some after, some r.incarnation⟩
    ∃ o l last,
      o.val = d + 1 ∧ l.val = xs.length ∧
      journal.request r w id request false s page ws = ok (last, false, ws) ∧
      last.id = w.id ∧ last.remaining.items = [] ∧
      last.trace.items = w.trace.items ++ [.Reply id ⟨none, none, o, l, some false⟩] ++
        ((xs.drop after.val).take (w.remaining.items.length + 1)).map Call.Send := by
  intro request
  have length := refused
  rw [List.length_drop] at length
  obtain ⟨o, l, ho, hl, next, call, saved⟩ :=
    Journal.dispatch valid bound w id request false page ws room
  have agree : Journal.decision r xs false request = .resume after.val := by
    simp [request, Journal.decision, V2.Journal.subscribe, (Journal.refinesCut valid).1,
      Nat.not_lt.mpr kept, show after.val ≤ xs.length by omega]
  have stop : Journal.complete w (xs.drop after.val) = false := by
    simp [Journal.complete]; omega
  rw [(Journal.refinesCut valid).1] at ho
  simp only [agree, V2.Journal.Decision.replay, V2.Journal.Decision.install, stop, Bool.and_false,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.append_nil] at call saved
  have unchanged : next = ws := alloc.vec.Vec.ext _ _ saved
  subst next
  exact ⟨o, l, _, ho, hl, call, rfl, List.drop_eq_nil_of_le refused.le, rfl⟩

end Refresh

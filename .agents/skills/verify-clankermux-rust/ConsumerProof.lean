import Consumer.Funs
import Refresh
import V2.RefreshReplay

open Aeneas Aeneas.Std Result consumer
open V2.Refresh

namespace ConsumerProof

theorem epoch (conn : Connection) (after : Option Std.U64) (previous : Option String) :
    let cursor := cli conn.welcome.incarnation (after.map UScalar.val) previous
    ∃ params, ask conn after previous = ok params ∧
      params.after = after ∧
      params.incarnation = after.map (fun _ => previous.getD conn.welcome.incarnation) ∧
      params.after.map UScalar.val = cursor.map Cursor.seq ∧
      params.incarnation = cursor.map Cursor.epoch := by
  intro cursor
  refine ⟨⟨after, after.map (fun _ => previous.getD conn.welcome.incarnation)⟩, ?_, rfl, rfl, ?_, ?_⟩
  all_goals cases after <;> cases previous <;>
    simp [ask, core.option.Option.map, ask.closure.Insts.CoreOpsFunctionFnOnceTupleU64String.call_once,
      core.option.Option.unwrap_or_else, ask.closure.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
      alloc.string.String.Insts.CoreCloneClone.clone, cursor, cli]

def observed (epoch : String) (s : consumer.proto.message.Subscribed) : Subscription :=
  ⟨epoch, s.latest.val, s.sessions.map (fun vs => vs.val.map Pages.project), s.next, s.gap.getD false⟩

def fetch : Option Start → Fetch
  | none => .current
  | some (.List p) => .list p.after
  | some (.Follow p) => .follow (p.sessions.val.map Pages.project) p.next

def received (s : entry.proto.message.Subscribed) : consumer.proto.message.Subscribed :=
  ⟨s.sessions, s.next, s.oldest, s.latest, s.gap⟩

theorem fields (epoch : String) (s : entry.proto.message.Subscribed) :
    let reply := received s
    reply.sessions = s.sessions ∧ reply.next = s.next ∧ reply.oldest = s.oldest ∧
    reply.latest = s.latest ∧ reply.gap = s.gap ∧
    observed epoch reply = Refresh.read epoch s ∧
    observed epoch reply = {
      epoch, latest := s.latest.val, sessions := s.sessions.map (fun v => v.val.map Pages.project)
      next := s.next, gap := s.gap.getD false } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rawStart (s : consumer.proto.message.Subscribed) :
    start s = ok (match s.sessions with
      | some rows => some (.Follow { sessions := rows, next := s.next })
      | none => if s.gap = some true then some (.List { after := none }) else none) := by
  rcases s with ⟨rows, n, oldest, latest, gap⟩
  cases rows <;> cases gap <;> try rename_i b; cases b
  all_goals simp [start, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    consumer.proto.message.ListParams.Insts.CoreDefaultDefault.default,
    consumer.core.option.Option.Insts.CoreDefaultDefault.default, core.cmp.impls.PartialEqBool.eq]

theorem refresh (epoch : String) (s : consumer.proto.message.Subscribed) :
    ∃ action, start s = ok action ∧ fetch action = V2.Refresh.begin (observed epoch s) := by
  refine ⟨_, rawStart s, ?_⟩
  cases rows : s.sessions <;> cases gap : s.gap <;>
    simp [rows, gap, fetch, V2.Refresh.begin, observed]
  grind

theorem subscribed (epoch : String) (oldest latest : Std.U64) (p : entry.proto.message.Page)
    (choice : V2.Journal.Decision) (accepted : choice ≠ .invalidRequest) :
    let reply := received (Journal.replyFor oldest latest p choice)
    let model := first epoch ⟨oldest.val, latest.val⟩ (Pages.page p) choice
    ∃ action, start reply = ok action ∧ model = some (observed epoch reply) ∧
      model.map V2.Refresh.begin = some (fetch action) := by
  intro reply model
  obtain ⟨action, run, same⟩ := refresh epoch reply
  have exactReply : model = some (observed epoch reply) := by
    cases choice <;> first | contradiction | rfl
  exact ⟨action, run, exactReply, by rw [exactReply, same]; rfl⟩

theorem dispatch {r : entry.journal.Registry} {xs d s}
    (valid : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (w : entry.journal.Writer) (id : Std.I64) (prior : Journal.Subscribers)
    (room : prior.val.length < Std.Usize.max) (page : entry.proto.message.Page)
    (after : Option Std.U64) (previous : Option String) :
    let cursor := cli r.incarnation (after.map UScalar.val) previous
    let cut := Journal.publicationCut r.config.limits xs
    let choice := V2.Journal.subscribe cut r.incarnation false
      (cursor.map Cursor.seq) (cursor.map Cursor.epoch)
    ∃ params, ∃ o l : Std.U64,
      ask ⟨⟨r.incarnation⟩⟩ after previous = ok params ∧
      o.val = cut.oldest ∧ l.val = cut.latest ∧
      Journal.serves r s xs w id ⟨params.after, params.incarnation⟩ false page prior o l choice ∧
      (choice ≠ .invalidRequest → ∃ action,
        start (received (Journal.replyFor o l page choice)) = ok action ∧
        (first r.incarnation cut (Pages.page page) choice).map V2.Refresh.begin = some (fetch action)) := by
  intro cursor cut choice
  obtain ⟨params, call, _, _, seq, key⟩ := epoch ⟨⟨r.incarnation⟩⟩ after previous
  obtain ⟨o, l, oldest, latest, serve⟩ :=
    Journal.dispatch valid bound w id ⟨params.after, params.incarnation⟩ false page prior room
  have choiceEq : Journal.decision r xs false ⟨params.after, params.incarnation⟩ = choice := by
    unfold Journal.decision
    dsimp only
    rw [seq, key]
  rw [choiceEq] at serve
  refine ⟨params, o, l, call, oldest, latest, serve, ?_⟩
  intro accepted
  obtain ⟨action, run, _, selected⟩ := subscribed r.incarnation o l page choice accepted
  have same : (⟨o.val, l.val⟩ : V2.Journal.Cut) = cut := by rw [oldest, latest]; rfl
  rw [same] at selected
  exact ⟨action, run, selected⟩

theorem rawAppend (prev : Pages.Output) (p : consumer.proto.message.Page)
    (fits : prev.val.length + p.sessions.val.length ≤ Std.Usize.max) :
    ∃ out, consumer.append prev p = ok (out, p.next.map fun n => { after := some n }) ∧
      out.val = prev.val ++ p.sessions.val := by
  cases n : p.next <;> simp [consumer.append, n,
    consumer.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend,
    lifecycle.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, fits]
  all_goals simp [alloc.vec.Vec.val]

theorem follow {size r after} (ready : Pages.Ready size r after) (cut : V2.Journal.Cut)
    (prev : Pages.Output)
    (fits : prev.val.length + (Pages.model size r after).sessions.length ≤ Std.Usize.max) :
    let model := next (prev.val.map Pages.project) (listed after cut (Pages.model size r after))
    ∃ p out more, entry.pages.Registry.page_of r r.state after = ok p ∧
      consumer.append prev { sessions := p.sessions, next := p.next } = ok (out, more) ∧
      out.val = prev.val ++ p.sessions.val ∧ out.val.map Pages.project = model.1 ∧
      more.map consumer.proto.message.ListParams.after = model.2.map some := by
  intro model
  obtain ⟨p, call, same⟩ := Pages.pageOf ready
  rw [← same] at fits
  obtain ⟨out, run, rows⟩ := rawAppend prev ⟨p.sessions, p.next⟩ (by simpa [Pages.page] using fits)
  refine ⟨p, out, _, call, run, rows, ?_, ?_⟩
  · simp [rows, model, next, listed, ← same, Pages.page]
  · cases h : p.next <;> simp [model, next, listed, ← same, Pages.page, h]

theorem watching {r : entry.journal.Registry} {start xs s ws w cut rows size n budget steps last out}
    (watch : Refresh.Watching r start xs s ws w
      (.subscribe (subscription r.incarnation cut (.inl (V2.Pages.list size n budget rows none))) :: steps))
    (ordered : V2.Pages.Ordered rows) (positive : 0 < n)
    (ran : Receives (catalog rows)
      (replace none (subscription r.incarnation cut (.inl (V2.Pages.list size n budget rows none))))
      steps last out)
    (finished : out.phase = .ready) :
    complete last out.sessions ∧ out.cursor = ⟨r.incarnation, s.seq.val⟩ := by
  rw [watch.latest]
  exact scanned (steps := steps) ordered positive watch.order ran finished

end ConsumerProof

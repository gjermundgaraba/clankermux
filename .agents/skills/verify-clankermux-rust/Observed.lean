import ReportProof
import PagesObservation
import PublicationSources
import AttentionProof
import V2.StatusEvents

open Aeneas Aeneas.Std Result
open ProgramProof

namespace Observed

open statuscheck.proto.message

def state : ProgramState → entry.proto.message.ProgramState
  | .Idle => .Idle
  | .Working => .Working
  | .Done => .Done
  | .Blocked => .Blocked
  | .Error => .Error

def record (r : StatusRecord) : entry.proto.message.StatusRecord :=
  ⟨r.id, state r.state, r.kind, r.app, r.title, r.msg, r.progress, r.updated_at, r.seen⟩

def attention (a : Attention) : entry.proto.message.Attention :=
  ⟨state a.state, a.kind, a.app, a.msg, a.record⟩

private theorem recordsAgree : Pages.record ∘ record = ProgramProof.record := by
  funext r
  cases r with
  | mk id st => cases st <;> rfl

private theorem attentionAgrees : Pages.attention ∘ attention = AttentionProof.projectedAttention := by
  funext a
  cases a with
  | mk st => cases st <;> rfl

def observe (s : entry.pages.Session) (r : statuscheck.Records) (inspect : Bool) :
    Result entry.proto.message.Session := do
  let v ← if inspect then r.resolved else ok (alloc.vec.Vec.new StatusRecord)
  let selected ← r.attention
  let all := alloc.vec.Vec.from (v.val.map record) (by simp)
  let current := {s with records := ⟨all, selected.map attention⟩}
  current.to_proto inspect

def view (s : entry.pages.Session) (r : statuscheck.Records) (inspect : Bool) : V2.Session :=
  let rows := (table r).rows
  { Pages.full s with
    programStatus := if inspect then some (V2.Program.resolved rows) else none
    attention := V2.Program.attention rows }

theorem session (s : entry.pages.Session) (h : Pages.Valid s) (r : statuscheck.Records)
    (key : Keyed r.by_id) (room : r.by_id.length ≤ Std.Usize.max)
    (fits : ∀ c ∈ r.by_id, V2.Program.depth c.2.1.id ≤ Std.Usize.max) (inspect : Bool) :
    ∃ t, observe s r inspect = ok t ∧ Pages.project t = view s r inspect := by
  obtain ⟨a, selected, best⟩ := AttentionProof.attention r key fits
  obtain ⟨v, resolved, rows⟩ := AttentionProof.resolved r key room
  have snapshot (all : alloc.vec.Vec StatusRecord) :
      let out := alloc.vec.Vec.from (all.val.map record) (by simp)
      let current := {s with records := ⟨out, a.map attention⟩}
      ∃ t, current.to_proto inspect = ok t ∧
        Pages.project t = { Pages.full s with
                           programStatus := if inspect then some (all.val.map ProgramProof.record) else none
                           attention := V2.Program.attention (table r).rows} := by
    intro out current
    obtain ⟨t, call, observed⟩ := Pages.session current ⟨h.titleLen, h.pathLen, h.ring, h.offset⟩ inspect
    refine ⟨t, call, ?_⟩
    cases inspect <;> simp [observed, Pages.full, current, V2.Session.view, out,
      recordsAgree, attentionAgrees, best]
  cases inspect
  · simpa [observe, view, selected] using snapshot (alloc.vec.Vec.new StatusRecord)
  · simpa [observe, view, selected, resolved, rows] using snapshot v

theorem announcement (s : entry.pages.Session) (h : Pages.Valid s) (r : statuscheck.Records)
    (key : Keyed r.by_id) (room : r.by_id.length ≤ Std.Usize.max)
    (fits : ∀ c ∈ r.by_id, V2.Program.depth c.2.1.id ≤ Std.Usize.max)
    (a : entry.journal.publication.Activity) (space : a.events.val.length < Std.Usize.max) :
    let current := view s r false
    ∃ t next, observe s r false = ok t ∧ a.announce t = ok next ∧
      Publication.summary next.announced = V2.Publication.summary current ∧
      next.events.val.map Publication.project = a.events.val.map Publication.project ++
        V2.Publication.announce (Publication.summary a.announced) current := by
  obtain ⟨t, call, viewed⟩ := session s h r key room fits false
  obtain ⟨next, effect, saved, appended⟩ := Publication.announcement a t space
  rw [viewed] at saved appended
  exact ⟨t, next, call, effect, saved, appended⟩

theorem reasonProjection (why : entry.proto.message.StatusReason) :
    Publication.reason why = match why with
      | .Report => .report
      | .Clear => .clear
      | .Prompt => .prompt
      | .Exit => .exit
      | .Restore => .restore
      | .Evicted => .evicted
      | .Ack => .ack := by
  cases why <;> rfl

def reason : StatusReason → entry.proto.message.StatusReason
  | .Report => .Report
  | .Clear => .Clear
  | .Prompt => .Prompt
  | .Exit => .Exit
  | .Restore => .Restore
  | .Evicted => .Evicted
  | .Ack => .Ack

def event : Event → Option entry.proto.message.Event
  | .ProgramStatusChanged id r why => some (.ProgramStatusChanged id (record r) (reason why))
  | .ProgramStatusRemoved id ids why => some (.ProgramStatusRemoved id ids (reason why))
  | _ => none

private theorem eventView {e : Event} {id : String} {c : V2.StatusChange}
    (same : ProgramProof.status id e = some c) :
    ∃ x, event e = some x ∧ Publication.project x = V2.Publication.Event.status id c := by
  have why (r) : Publication.reason (reason r) = ProgramProof.reason r := by cases r <;> rfl
  have fields (r) : Pages.record (record r) = ProgramProof.record r := congrFun recordsAgree r
  cases e <;> simp [ProgramProof.status] at same
  all_goals
    obtain ⟨rfl, rfl⟩ := same
    simp [event, Publication.project, V2.Publication.Event.status, fields, why]

private theorem batch {id : String} {sent : List Event} {changes : List V2.StatusChange}
    (same : sent.map (ProgramProof.status id) = changes.map some) :
    ∃ xs : List entry.proto.message.Event, sent.map event = xs.map some ∧
      xs.map Publication.project = changes.map (V2.Publication.Event.status id) := by
  induction sent generalizing changes with
  | nil => cases changes <;> simp_all
  | cons e rest ih =>
    cases changes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      obtain ⟨x, e', c'⟩ := eventView head
      obtain ⟨xs, a, b⟩ := ih tail
      exact ⟨x :: xs, by simp [e', a], by simp [c', b]⟩

theorem validEvents {id : String} {sent : List Event} {changes : List V2.StatusChange}
    (same : sent.map (ProgramProof.status id) = changes.map some)
    (valid : V2.Publication.ValidChanges changes) :
    ∃ xs : List entry.proto.message.Event, sent.map event = xs.map some ∧
      ∀ x ∈ xs, (Publication.project x).valid := by
  obtain ⟨xs, sent', projected⟩ := batch same
  refine ⟨xs, sent', fun x member => ?_⟩
  have h := List.mem_map_of_mem (f := Publication.project) member
  rw [projected] at h
  obtain ⟨change, source, eq⟩ := List.mem_map.mp h
  exact eq ▸ valid id change source

open entry.journal.publication

theorem report (s : statuscheck.Session) (report : statuscheck.ghostty_vt.ProgramStatus)
    (now : String) (fits : now.toByteArray.size ≤ Std.U32.max)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length < Std.Usize.max) (tick : s.records.tick.val < Std.U64.max)
    (capacity : s.events.val.length + 2 ≤ Std.Usize.max) (p : Pending) :
    let result := V2.Program.applyReport (table s.records) s.records_limit.val (ReportProof.project report) now
    ∃ next sent, ∃ v : alloc.vec.Vec entry.proto.message.Event, ∃ out,
      s.apply_status_report report (toStr now fits) = ok next ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ table next.records = result.2 ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      V2.Program.Ordered (table next.records).rows ∧ next.events.val = s.events.val ++ sent ∧ sent.map event = v.val.map some ∧
      Pending.emit_all p v = ok out ∧
      out.items.map Publication.project = p.items.map Publication.project ++
        result.1.map (V2.Publication.Event.status s.id) := by
  intro result
  obtain ⟨next, sent, call, id, limit, update, keys, marks, sorted, append, messages⟩ :=
    ReportProof.session s report now fits k m order room tick capacity
  obtain ⟨xs, transfer, visible⟩ := batch messages
  have size : xs.length ≤ Std.Usize.max := by
    have count := congrArg List.length transfer
    have bounded : next.events.val.length ≤ Std.Usize.max := next.events.property
    simp only [List.length_map, append, List.length_append] at bounded count
    omega
  let v := alloc.vec.Vec.from xs size
  refine ⟨next, sent, v, _, call, id, limit, update, keys, marks, sorted, append, ?_, Publication.emitAll p v, ?_⟩
  · simpa [v] using transfer
  · simp [v, Publication.append, visible, result]

namespace Example

private def start : statuscheck.Session :=
  let prior : StatusRecord :=
    ⟨"old", .Done, none, none, none, none, none, "then", some true⟩
  ⟨⟨[("old", prior, 1#u64)], 1#u64⟩, 1#usize, "terminal", .new _, .new _⟩

private def blocked : statuscheck.ghostty_vt.ProgramStatus :=
  ⟨.Blocked, .Permission, some 47#u8, "build/test", "tool", "title", "confirm?"⟩

private def expected : V2.StatusRecord :=
  { id := "build/test", state := .blocked, kind := some "permission", app := some "tool"
    title := some "title", msg := some "confirm?", progress := some 47, updatedAt := "now" }

private def live : entry.pages.Live :=
  ⟨some 39#u32, ⟨81#u16, 24#u16, "job", "/src"⟩,
    ⟨⟨[], 0⟩, 95#u64, ⟨[], 0⟩, 4#u64, 0#usize, 0#usize⟩⟩

private def terminal : entry.pages.Session :=
  ⟨"terminal", "", .new _, "/", .Keep, "created", none, none, 4#usize,
    .new _, .Fixed, none, ⟨.new _, none⟩, none, .Live live⟩

private theorem valid : Pages.Valid terminal := by
  constructor
  · change 3 ≤ Std.U32.max; scalar_tac
  · change 4 ≤ Std.U32.max; scalar_tac
  · intro l eq
    change entry.pages.Body.Live live = entry.pages.Body.Live l at eq
    cases eq
    change 0 ≤ Std.Usize.max; scalar_tac
  · change 95 ≤ Std.U64.max; scalar_tac

private theorem fitsNow : "now".toByteArray.size ≤ Std.U32.max := by
  rw [String.size_toByteArray]
  change 3 ≤ Std.U32.max
  scalar_tac

private def summaryBefore : Announced := ⟨"job", "/src", none, none⟩

private def trigger (v : alloc.vec.Vec entry.proto.message.Event) : Activity :=
  ⟨summaryBefore, v⟩

private def focus : V2.Attention :=
  ⟨.blocked, some "permission", some "tool", some "confirm?", "build/test"⟩

private def recordFree : V2.Session :=
  { Pages.full terminal with programStatus := none, attention := some focus }

theorem eviction :
    ∃ next sent, ∃ v : alloc.vec.Vec entry.proto.message.Event, ∃ current announced out,
      start.apply_status_report blocked (toStr "now" fitsNow) = ok next ∧
      table next.records = ⟨2, [⟨expected, 2⟩]⟩ ∧
      next.events.val = sent ∧ sent.map event = v.val.map some ∧
      observe terminal next.records false = ok current ∧
      (trigger v).announce current = ok announced ∧
      Pending.emit_all ⟨[], 0⟩ announced.events = ok out ∧
      out.items.map Publication.project =
        [.programStatusChanged "terminal" expected .report,
         .programStatusRemoved "terminal" ["old"] .evicted, .sessionChanged recordFree] ∧
      ∀ inspect : Bool, ∃ reply,
        observe terminal next.records inspect = ok reply ∧
        (Pages.project reply).programStatus = (if inspect then some [expected] else none) ∧
        (Pages.project reply).attention = some focus := by
  have k : Keyed start.records.by_id := by simp [Keyed, start]
  have m : Marked start.records.by_id := by
    simp [Marked, start, V2.Program.hasMark, ProgramProof.record, ProgramProof.state, V2.Program.ackable]
  have order : V2.Program.Ordered (table start.records).rows := by
    simp [V2.Program.Ordered, table, start]
  have room : start.records.by_id.length < Std.Usize.max := by simp [start]; scalar_tac
  have tick : start.records.tick.val < Std.U64.max := by simp [start]; scalar_tac
  have capacity : start.events.val.length + 2 ≤ Std.Usize.max := by simp [start]; scalar_tac
  obtain ⟨next, sent, v, out, call, _, _, post, keys, _, _, events, transfer, emit, batch⟩ :=
    report start blocked "now" fitsNow k m order room tick capacity ⟨[], 0⟩
  have stored : table next.records = ⟨2, [⟨expected, 2⟩]⟩ :=
    post.trans (by decide +kernel)
  have fits : ∀ c ∈ next.records.by_id, V2.Program.depth c.2.1.id ≤ Std.Usize.max := by
    intro c hc
    have mem : row c ∈ (table next.records).rows := List.mem_map_of_mem hc
    rw [stored] at mem
    simp only [List.mem_singleton] at mem
    change V2.Program.depth (row c).record.id ≤ _
    rw [mem]
    change 2 ≤ Std.Usize.max; scalar_tac
  have size : next.records.by_id.length ≤ Std.Usize.max := by
    have count := congrArg (fun t => t.rows.length) stored
    simp [table] at count
    rw [count]
    scalar_tac
  have payload : v.val.map Publication.project =
      [.programStatusChanged "terminal" expected .report,
       .programStatusRemoved "terminal" ["old"] .evicted] := by
    rw [Publication.emitAll] at emit
    obtain rfl := ok_injective emit
    exact batch.trans (by decide +kernel)
  have space : (trigger v).events.val.length < Std.Usize.max := by
    have count := congrArg List.length payload
    simp at count
    change v.val.length < Std.Usize.max
    rw [count]
    scalar_tac
  obtain ⟨current, announced, plain, notify, _, more⟩ :=
    announcement terminal valid next.records keys size fits (trigger v) space
  refine ⟨next, sent, v, current, announced, _, call, stored, ?_, transfer, plain, notify,
    Publication.emitAll ⟨[], 0⟩ announced.events, ?_, ?_⟩
  · simpa [start] using events
  · have plainView : view terminal next.records false = recordFree := by
      unfold view
      rw [stored]
      rfl
    rw [plainView, V2.Publication.attentionChanged _ _ (by intro h; cases h)] at more
    simpa [Publication.append, trigger, payload] using more
  intro inspect
  obtain ⟨reply, run, snapshot⟩ := session terminal valid next.records keys size fits inspect
  refine ⟨reply, run, ?_⟩
  rw [snapshot]
  unfold view
  rw [stored]
  cases inspect <;> decide +kernel

end Example

end Observed

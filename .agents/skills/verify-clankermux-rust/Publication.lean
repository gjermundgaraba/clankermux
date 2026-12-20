import Subscription
import PagesView
import V2.Publication

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Journal (Frame Subscribers)
open proto.message

namespace Publication

def reason : StatusReason → V2.StatusReason
  | .Report => .report
  | .Clear => .clear
  | .Prompt => .prompt
  | .Exit => .exit
  | .Restore => .restore
  | .Evicted => .evicted
  | .Ack => .ack

def progress : proto.message.ProgressState → V2.Publication.Progress
  | .Remove => .remove
  | .Set => .set
  | .Error => .error
  | .Indeterminate => .indeterminate
  | .Pause => .pause

def project : Event → V2.Publication.Event
  | .SessionCreated s => .sessionCreated (Pages.project s)
  | .SessionChanged s => .sessionChanged (Pages.project s)
  | .SessionExited s => .sessionExited (Pages.project s)
  | .SessionRemoved id => .sessionRemoved id
  | .ProgramStatusChanged id r why => .programStatusChanged id (Pages.record r) (reason why)
  | .ProgramStatusRemoved id ids why => .programStatusRemoved id ids.val (reason why)
  | .Bell id => .bell id
  | .Notification id t b => .notification id t b
  | .Progress id state n => .progress id (progress state) (n.map UScalar.val)
  | .CommandStarted id offset => .commandStarted id offset.val
  | .CommandEnded id offset code => .commandEnded id offset.val (code.map IScalar.val)
  | .AttachmentOpened id handle p ro => .attachmentOpened id handle.val (Pages.peer p) ro
  | .AttachmentClosed id handle why => .attachmentClosed id handle.val why

def terminal : Option runner.Entry → Option Std.U64
  | some (.Standalone t) => some t
  | some (.Command t _ _) => t
  | none => none

def visible (m : Slots runner.Entry) (id : String) := (terminal (m id)).isSome

theorem lookup (s : State) (id : String) : s.terminal id = ok (terminal (s.sessions id)) := by
  simp only [State.terminal, SlotsEntry.get, bind_ok]
  rcases s.sessions id with _ | (_ | _) <;>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, terminal, runner.Entry.terminal,
      entry.core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  split <;> rfl

theorem variant (e : Event) : (project e).ctorIdx = e.ctorIdx := by
  cases e <;> rfl

theorem discriminator (e : Event) : (project e).kind.name =
    match e with
    | .SessionCreated .. => "session_created"
    | .SessionChanged .. => "session_changed"
    | .SessionExited .. => "session_exited"
    | .SessionRemoved .. => "session_removed"
    | .ProgramStatusChanged .. => "program_status_changed"
    | .ProgramStatusRemoved .. => "program_status_removed"
    | .Bell .. => "bell"
    | .Notification .. => "notification"
    | .Progress .. => "progress"
    | .CommandStarted .. => "command_started"
    | .CommandEnded .. => "command_ended"
    | .AttachmentOpened .. => "attachment_opened"
    | .AttachmentClosed .. => "attachment_closed" := by
  cases e <;> rfl

theorem coverage (s : proto.message.Session) (r : StatusRecord) (k : V2.EventKind) :
    ∃ e : Event, (project e).kind = k := by
  cases k
  · exact ⟨.SessionCreated s, rfl⟩
  · exact ⟨.SessionChanged s, rfl⟩
  · exact ⟨.SessionExited s, rfl⟩
  · exact ⟨.SessionRemoved s.id, rfl⟩
  · exact ⟨.ProgramStatusChanged s.id r .Report, rfl⟩
  · exact ⟨.ProgramStatusRemoved s.id (alloc.vec.Vec.from [r.id] (by simp; scalar_tac)) .Clear, rfl⟩
  · exact ⟨.Bell s.id, rfl⟩
  · exact ⟨.Notification s.id "" "", rfl⟩
  · exact ⟨.Progress s.id .Remove none, rfl⟩
  · exact ⟨.CommandStarted s.id 0#u64, rfl⟩
  · exact ⟨.CommandEnded s.id 0#u64 none, rfl⟩
  · exact ⟨.AttachmentOpened s.id 1#u64 ⟨"", ""⟩ false, rfl⟩
  · exact ⟨.AttachmentClosed s.id 1#u64 "closed", rfl⟩

theorem envelope (s : State) (e : Event)
    (bound : UScalar.inBounds .U64 (s.seq.val + 1)) :
    V2.EventKind.all[e.ctorIdx]? = some (project e).kind ∧
    ∃ n : Std.U64, n.val = s.seq.val + 1 ∧
      let choice := V2.Publication.offer (visible s.sessions) s.seq.val (project e)
      choice = (if choice.isSome then some ⟨n.val, project e⟩ else none) ∧
      stamp s e = ok (if choice.isSome then (some (.Event, 0#u32, ⟨n, e⟩), {s with seq := n})
                      else (none, s)) := by
  obtain ⟨n, add, hn⟩ := checkedSum s.seq 1#u64 bound (by simp)
  refine ⟨by rw [← variant, V2.Publication.kindIndex], n, hn, ?_⟩
  cases e <;> simp [stamp, add, journal.publication.encode_json_frame, project, V2.Publication.offer,
    V2.Publication.allow, hn, lookup, visible, Pages.project]
  rename_i session
  by_cases h : terminal (s.sessions session.id) = none <;> simp [h]
  simp [Option.isSome_iff_ne_none, h]

def accepts (w : journal.Writer) := !w.remaining.items.isEmpty

def sent (b : Frame) (w : journal.Writer) : journal.Writer :=
  { w.record (.Send b) with remaining := { w.remaining with items := w.remaining.items.tail } }

private theorem visitAll (b : Frame) (xs : List journal.Writer) :
    visit fanout.closure.Insts.CoreOpsFunctionFnMutTupleWriterPairBoolWriter xs b =
      ok (xs.map (sent b), (xs.filter accepts).map (sent b)) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [visit, fanout.closure.Insts.CoreOpsFunctionFnMutTupleWriterPairBoolWriter.call_mut,
      Journal.copyFrame, bind_ok, journal.Writer.send, List.filter_cons, List.map_cons]
    simp [ih]
    cases h : w.remaining.items <;> simp [accepts, h, sent]

theorem fanOut (b : Frame) (ws : Subscribers) :
    ∃ next, fanout ws b = ok (⟨ws.val.map (sent b), 0⟩, next) ∧
      next.val = (V2.Publication.survivors accepts ws.val).map (sent b) := by
  have size : (ws.val.filter accepts).length ≤ Std.Usize.max :=
    (List.length_filter_le ..).trans (by scalar_tac)
  simp [fanout, retain, visitAll, V2.Publication.survivors, size]

abbrev Encoder := entry.proto.frame.FrameType → Std.U32 → Numbered → Frame

structure Receipt where
  envelope : Numbered
  attempts : List journal.Writer

def publish (r : journal.Registry) (m : Slots runner.Entry) (encode : Encoder)
    (s : journal.State) (ws : Subscribers) (e : Event) :
    Result (Option Receipt × journal.State × Subscribers) := do
  let (out, _) ← stamp ⟨m, s.seq⟩ e
  match out with
  | none => ok (none, s, ws)
  | some (tag, channel, body) =>
    let bytes := encode tag channel body
    let (attempts, next) ← fanout ws bytes
    let t ← r.emit s bytes
    ok (some ⟨body, attempts.items⟩, t, next)

theorem commit {r : journal.Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (m : Slots runner.Entry) (encode : Encoder) (ws : Subscribers) (e : Event)
    (allowed : V2.Publication.allow (visible m) (project e))
    (bound : xs.length < Std.U64.max)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : ∀ n : Std.U64, n.val = xs.length + 1 →
      2 * r.config.limits.max_frame.val + (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max) :
    ∃ n : Std.U64, n.val = xs.length + 1 ∧
      let b := encode .Event 0#u32 ⟨n, e⟩
      ∃ t k next,
        publish r m encode s ws e = ok (some ⟨⟨n, e⟩, ws.val.map (sent b)⟩, t, next) ∧
        Journal.Valid r.config.limits (xs ++ [b]) k t ∧ t.seq = n ∧
        next.val = (V2.Publication.survivors accepts ws.val).map (sent b) := by
  have h := valid.seq
  obtain ⟨_, n, hn, _, accepted⟩ := envelope ⟨m, s.seq⟩ e (by simp; scalar_tac)
  simp [V2.Publication.offer, allowed] at accepted
  simp [h] at hn
  refine ⟨n, hn, ?_⟩
  let b := encode .Event 0#u32 ⟨n, e⟩
  obtain ⟨next, sentAll, saved⟩ := fanOut b ws
  obtain ⟨count, bytes⟩ := (valid.minimal.2 d).mpr le_rfl
  have size : 2 * r.config.limits.max_frame.val + b.val.length ≤ Std.Usize.max := room n hn
  obtain ⟨t, k, advance, updated⟩ :=
    Journal.emit valid b (by scalar_tac) cap (by omega) (by scalar_tac)
  refine ⟨t, k, next, ?_, updated, UScalar.eq_of_val_eq (by simp [updated.seq, hn]), saved⟩
  unfold b at sentAll advance
  simp [publish, accepted, sentAll, advance]

theorem suppress {s : journal.State} (r : journal.Registry) (m : Slots runner.Entry)
    (encode : Encoder) (ws : Subscribers) (session : proto.message.Session)
    (gone : visible m session.id = false) :
    publish r m encode s ws (.SessionChanged session) = ok (none, s, ws) := by
  have absent : terminal (m session.id) = none := by simpa [visible] using gone
  simp [publish, stamp, lookup, absent]

theorem subscribeLive {r : journal.Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (w : journal.Writer) (id : Std.I64)
    (p : SubscribeParams) (active : Bool) (page : Page) (prior : Subscribers)
    (room : prior.val.length < Std.Usize.max) (b : Frame) :
    let choice := Journal.decision r xs active p
    let due := choice.replay xs
    let install := choice.install active (Journal.complete w due)
    ∃ o l registered next, o.val = (Journal.publicationCut r.config.limits xs).oldest ∧
      l.val = xs.length ∧
      let last := Journal.attempts (w.record (Journal.firstCall id p active o l page choice)) due
      let subscribers := prior.val ++ (if install then [last] else [])
      journal.request r w id p active s page prior = ok (last, active || install, registered) ∧
      fanout registered b = ok (⟨subscribers.map (sent b), 0⟩, next) ∧
      next.val = (V2.Publication.survivors accepts subscribers).map (sent b) := by
  obtain ⟨o, l, ho, hl, registered, run, placed⟩ := Journal.dispatch valid bound w id p active page prior room
  obtain ⟨next, attempts, saved⟩ := fanOut b registered
  rw [placed] at attempts saved
  exact ⟨o, l, registered, next, ho, hl, run, attempts, saved⟩

namespace Example

open Journal.Example

private def viewer (n : Nat) : journal.Writer := ⟨1#u64, ⟨[], 0⟩, ⟨List.replicate n (), 0⟩⟩

private def empty : Subscribers := .from [] (by simp)

theorem firstLive (page : Page) (id : Std.I64) :
    ∃ s registered next w, journal.init = ok s ∧
      journal.request registry (viewer 0) id ⟨none, none⟩ false s page empty = ok (w, true, registered) ∧
      w.trace.items = [.Reply id ⟨some page.sessions, page.next, 1#u64, 0#u64, none⟩] ∧
      fanout registered pair = ok (⟨[sent pair w], 0⟩, next) ∧ next.val = [] := by
  obtain ⟨s, init, valid⟩ := Journal.initial registry.config.limits
  obtain ⟨o,l,reg,next,ho,hl,req,calls,kept⟩ := subscribeLive valid (by simp; scalar_tac)
    (viewer 0) id ⟨none, none⟩ false page empty (by simp [empty]; scalar_tac) pair
  rw [UScalar.eq_of_val_eq (show o.val = (1#u64).val by rw [ho]; rfl),
    UScalar.eq_of_val_eq (show l.val = (0#u64).val by rw [hl]; rfl)] at req calls kept
  exact ⟨s, reg, next, _, init, req, rfl, calls, kept⟩

theorem refusedReplay (page : Page) (id : Std.I64) :
    let frames := [pair, pair, four, three]
    ∃ s registered next w, Journal.Published registry frames s ∧
      journal.request registry (viewer 1) id ⟨some 2#u64, some "live"⟩ false s page empty =
        ok (w, false, registered) ∧
      w.trace.items = [.Reply id ⟨none, none, 3#u64, 4#u64, some false⟩, .Send four, .Send three] ∧
      fanout registered pair = ok (⟨[], 0⟩, next) ∧ next.val = [] := by
  intro frames
  have bound : frames.length < Std.U64.max := by simp [frames]; scalar_tac
  obtain ⟨s,d,built,valid⟩ := Journal.history registry frames bound (by simp [registry]; scalar_tac)
    (by simp [registry]; scalar_tac) (by simp [frames, registry, pair, four, three]; scalar_tac)
  obtain ⟨o,l,reg,next,ho,hl,req,calls,kept⟩ := subscribeLive valid bound (viewer 1) id
    ⟨some 2#u64, some "live"⟩ false page empty (by simp [empty]; scalar_tac) pair
  rw [UScalar.eq_of_val_eq (show o.val = (3#u64).val by rw [ho]; rfl),
    UScalar.eq_of_val_eq (show l.val = (4#u64).val by rw [hl]; rfl)] at req calls kept
  exact ⟨s, reg, next, _, built, req, rfl, calls, kept⟩

end Example
end Publication

import ChannelReport
import OrderTrace
import Resize

open Aeneas Aeneas.Std Result order OrderMap OrderSlot OrderBatch OrderState ExitChoice

namespace ClaimOrder

def batch (s : summary_drain.Session) (row : Row) : Batch :=
  ⟨s, some (.SessionChanged row)⟩

theorem reserve {src st cut s row used high prior} (valid : Valid src st used high prior)
    (held : Capture src st (batch s row) cut) :
    ∃ out after, summary_drain.claim start src.handle s row true = ok (out, after) ∧
      after.events.val = [] ∧ Release src (batch s row) after out ∧
      Valid src (finish st cut after out) used high prior ∧
      ∀ xs, Run src (finish st cut after out) xs → Correct src st.now prior xs := by
  obtain ⟨after, out, release, empty, _⟩ := capture held
  refine ⟨out, after, ?_, empty, release, allocated valid held release,
    fun _ next => correct (.reserve held release next) valid⟩
  obtain ⟨d, run, published⟩ := release
  change s.drain src.handle (some (.SessionChanged row)) = ok (d, after) at run
  simp [summary_drain.claim, SummaryDrain.changes, run, published]

private def size : entry.proto.message.Size := ⟨80#u16, 24#u16, none, none⟩
private def writer (id : Std.U64) : entry.size.Attachment := ⟨id, some ⟨80#u16, 24#u16⟩, false⟩
private def sitting (owner : Std.U64) : entry.size.Session :=
  ⟨⟨size, none, none, false, false⟩, none, .Live ⟨none, false⟩,
    .from [writer 1#u64, writer 2#u64] (by scalar_tac), .Latest, some owner⟩
private def key : entry.proto.message.Viewport := ⟨size, some .Claim, none⟩

theorem inactiveResize :
    let s := sitting 2#u64
    let viewer := some (writer 1#u64)
    let profile : entry.proto.message.Profile := ⟨none, none, none, some .Dark⟩
    let drag : entry.proto.message.Viewport :=
      ⟨⟨70#u16, 20#u16, some 10#u32, some 18#u32⟩, some .Follow, some profile⟩
    Submission.find s.attached.val 1#u64 = ok viewer ∧
      entry.size.submit s viewer 1#u64 drag false = ok (false, s, viewer, false) := by
  intro s viewer profile drag
  have clean : Submission.clean s := by simp [Submission.clean, s, sitting, writer]
  have inert := Submission.process s clean 1#u64 drag
  have act : ActiveSize.plan s 1#u64 drag.intent = .ignore := by
    simp [ActiveSize.plan, s, sitting, drag, Sizing.intent, Sizing.policy, ActiveSize.writers,
      V2.Size.decideReport, V2.Size.mayFollow, writer]
  rw [Submission.processed, act] at inert
  refine ⟨?_, inert.1 viewer false⟩
  simp [Submission.find, s, sitting, List.findM?, entry.size.selected, viewer, writer]; rfl

theorem solo :
    let other : entry.size.Attachment := ⟨2#u64, none, true⟩
    let s := {sitting 2#u64 with size_owner := none, attached := .from [writer 1#u64, other] (by scalar_tac)}
    let drag : entry.proto.message.Viewport := ⟨⟨110#u16, 32#u16, none, none⟩, some .Follow, none⟩
    let updated : entry.size.Attachment := ⟨1#u64, some ⟨110#u16, 32#u16⟩, false⟩
    entry.size.submit s (some (writer 1#u64)) 1#u64 drag false =
      ok (false, {s with body := .Live ⟨some ⟨drag, 1#u64, true⟩, true⟩}, some updated, true) := by
  intro other s drag updated
  have act : ActiveSize.plan s 1#u64 drag.intent = .delay := by
    simp [ActiveSize.plan, s, sitting, drag, Sizing.intent, Sizing.policy, ActiveSize.writers,
      V2.Size.decideReport, V2.Size.mayFollow, writer, other]
  simp only [entry.size.submit, ActiveSize.reportAction, act, ActiveSize.action, bind_ok]
  simp [entry.size.Session.live_mut,
    Sizing.recordViewport, s, sitting, writer, drag, Sizing.viewer, Sizing.cells, entry.size.queue, updated]

theorem switch (owner : Std.U64) :
    let s := sitting owner
    let viewer := some (writer 1#u64)
    Submission.clean s ∧ Submission.find s.attached.val 1#u64 = ok viewer ∧
      ∃ out, entry.size.submit s viewer 1#u64 key false =
          ok (decide (owner ≠ 1#u64), out, viewer, false) ∧
        {Sizing.proposed out with viewers := (Sizing.before s).viewers} = Sizing.before (sitting 1#u64) ∧ out.trace.target = some size := by
  intro s viewer
  have clean : Submission.clean s := by simp [Submission.clean, s, sitting, writer]
  have found : Submission.find s.attached.val 1#u64 = ok viewer := by
    simp [Submission.find, s, sitting, List.findM?, entry.size.selected, viewer, writer]; rfl
  have act : ActiveSize.plan s 1#u64 key.intent = .immediate := by
    simp [ActiveSize.plan, s, sitting, key, Sizing.intent, Sizing.policy, ActiveSize.writers,
      V2.Size.decideReport, writer]
  obtain ⟨a, _, _, updated, got, _, _, recorded, call⟩ := Submission.claim s clean _ _ act
  cases ok_injective (found.symm.trans got)
  subst updated
  simp only [s, sitting, Option.isNone_none, ite_true] at call
  obtain ⟨out, run, _, next, target, _⟩ := call trivial
  refine ⟨clean, found, out, ?_, ?_, target⟩
  · simpa [key, size, writer, viewer, Sizing.intent, Sizing.report, Sizing.dimensions, Sizing.before,
      Sizing.state, Sizing.viewer, Sizing.cells, Sizing.policy, ActiveSize.writers, Submission.window,
      V2.Size.Window.receive,
      V2.Size.Window.plan, V2.Size.decideReport, V2.Size.Window.claim, V2.Size.State.record,
      V2.Size.State.select] using! run
  · have current := congrArg (fun w => w.state) next.symm
    simpa [s, key, size, writer, sitting, Sizing.intent, Sizing.report, Sizing.dimensions, Sizing.before,
      Sizing.state, Sizing.viewer, Sizing.cells, Sizing.policy, ActiveSize.writers, Submission.window,
      V2.Size.Window.receive,
      V2.Size.Window.plan, V2.Size.decideReport, V2.Size.Window.claim, V2.Size.State.record,
      V2.Size.State.select] using! current

theorem sameGrid (engine : entry.resize.Session) (l : entry.resize.Live)
    (live : engine.body = .Live l) (grid : Resize.current l.term = Sizing.dimensions size) :
    ∃ next, engine.resize_to size.cols size.rows size.cell_width size.cell_height = ok (false, next) ∧
      next.body = .Live {l with term := {l.term with size := Resize.report l.term.size size}} := by
  rw [Resize.resizeTo engine l live size, ite_eq_left grid]
  exact ⟨_, rfl, rfl⟩

private def attachment (id : Std.U64) : entry.proto.message.AttachmentInfo :=
  ⟨id, ⟨"cli", "1"⟩, false, (writer id).viewport, "start", none⟩

private def row (i : Nat) : Row :=
  ⟨"t", if i = 0 then "" else "delayed", .Running, .new _, "/", none, 80#u16, 24#u16, "", "", .Keep,
    "start", none, none, 0#u64, 0#u64,
    if i = 0 then .new _ else .from [attachment 1#u64, attachment 2#u64] (by simp; scalar_tac),
    none, none, none, ⟨.Latest, if i = 0 then none else some (if i < 2 then 2#u64 else 1#u64)⟩⟩

private def source : Source :=
  ⟨"t", 9#u64, Pages.project ∘ row, row, id, fun _ => false, 0,
    fun _ => rfl, fun _ => rfl, rfl, strictMono_id, by simp⟩

private def first : Slot := ⟨9#u64, 0#u64, none⟩
private def slots := put (fun _ => none) "t" .standalone first
private def old : Batch := batch ⟨.new _, 0#u64⟩ (row 1)
private def waiting : State := ⟨1, 1, [[1]], slots⟩
private def fresh : summary_drain.Session := ⟨.new _, 1#u64⟩

theorem overtake :
    let viewer := some (writer 1#u64)
    ∃ send again one two out after xs,
      entry.size.submit (sitting 2#u64) viewer 1#u64 key false = ok (send, one, viewer, false) ∧
      {Sizing.proposed one with viewers := (Sizing.before (sitting 2#u64)).viewers} = Sizing.before (sitting 1#u64) ∧
      (Sizing.proposed one).owner = (row 2).size.owner.map UScalar.val ∧
      summary_drain.claim start source.handle fresh (row 2) send = ok (out, after) ∧
      entry.size.submit (sitting 1#u64) viewer 1#u64 key false = ok (again, two, viewer, false) ∧
      (Sizing.proposed two).owner = (row 2).size.owner.map UScalar.val ∧
      summary_drain.claim start source.handle after (row 2) again = ok (start, after) ∧
      Trace source xs ∧ V2.Summary.Follows source.history 0 (rows xs) ∧
      (ExitChoice.raw xs).map Prod.snd = [.SessionCreated (row 0), .SessionChanged (row 2), .SessionChanged (row 1)] ∧
      (sent xs).map Prod.snd = [.SessionCreated (row 0), .SessionChanged (row 2), .SessionChanged (row 2)] := by
  intro viewer
  obtain ⟨_, _, one, grant, newOwner, _⟩ := switch 2#u64
  obtain ⟨_, _, two, repeatCall, same, _⟩ := switch 1#u64
  have init : Valid source ⟨0, 0, [], slots⟩ [] 0 0 := Valid.initial (s := first)
    (by change terminal (put _ "t" _ _ "t") = _; rw [OrderMap.read]; rfl)
    ⟨rfl, rfl, le_rfl, by simp, fun _ => rfl⟩
  have label : Capture source ⟨0, 0, [], slots⟩ old 1 :=
    ⟨rfl, by change 0 + 1 ≤ Std.U64.max; scalar_tac, rfl, Nat.zero_le _, fun _ => Iff.rfl⟩
  have valid : Valid source waiting [] 0 0 := init.grant 1 1 label.later label.locked
  have held : Capture source waiting (batch fresh (row 2)) 2 :=
    ⟨rfl, by change 1 + 1 ≤ Std.U64.max; scalar_tac, rfl, by decide, fun _ => Iff.rfl⟩
  obtain ⟨out, after, issued, _, released, _, _⟩ := reserve valid held
  have both : Valid source ⟨2, 2, [[2], [1]], slots⟩ [] 0 0 := valid.grant 2 1 held.later held.locked
  obtain ⟨_, m, newer, next⟩ := both.consume (left := []) (right := [[1]]) (tail := []) (p := 2#u64) rfl
  obtain ⟨_, n, older, _⟩ := next.consume (left := [[]]) (right := []) (tail := []) (p := 1#u64) rfl
  have run : Run source waiting [.summary (source.item m 2 2 (row 2)), .summary (source.item n 2 1 (row 2))] :=
    granted held (.consume (left := []) (right := [[1]]) (tail := []) rfl newer
      (.consume (left := [[]]) (right := []) (tail := []) rfl older .stop))
  obtain ⟨s, made, launched⟩ := launch source (fun _ => none) rfl .standalone
  have eq : first = s := ok_injective (show ok first = ok s from made)
  subst s
  have trace := launched _ (granted label run)
  exact ⟨_, _, one, two, out, after, _, grant, newOwner, congrArg V2.Size.State.owner newOwner, issued,
    repeatCall, congrArg V2.Size.State.owner same, rfl,
    trace, trace.follows, rfl, rfl⟩

end ClaimOrder

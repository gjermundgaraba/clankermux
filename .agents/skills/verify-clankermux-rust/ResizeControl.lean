import ResizeOrder.Funs
import Resize

open Aeneas Aeneas.Std Result entry
open scoped resize_order

namespace ResizeControl

def params (p : proto.message.ResizeParams) : resize_order.proto.message.ResizeParams :=
  ⟨p.session, p.cols, p.rows, p.policy⟩

def size (s : proto.message.Size) : resize_order.proto.message.Size :=
  ⟨s.cols, s.rows, s.cell_width, s.cell_height⟩

def call (r : proto.message.Viewport) : resize_order.proto.message.Viewport × resize_order.Source :=
  (⟨size r.size, r.intent, r.profile⟩, .Resize)

def initial (cur : proto.message.Size) (a b : Bool) : resize_order.Calls :=
  ⟨none, false, none, size cur, a, b⟩

theorem order (p : proto.message.ResizeParams) (cur : proto.message.Size) (a b : Bool) :
    let start := initial cur a b
    ∃ input, entry.size.explicit p cur = ok input ∧
      resize_order.route start (params p) = ok ((p.policy.isSome && a) || (input.isSome && b),
        {start with policy := p.policy, read := input.isSome, report := input.map call}) := by
  rcases p with ⟨_, c, r, pol⟩
  cases c <;> cases r <;> cases pol <;>
    simp [entry.size.explicit, core.option.Option.unwrap_or, lift, initial, params, size, call,
      resize_order.route, resize_order.Calls.set_policy, resize_order.Calls.size, resize_order.Calls.apply_report,
      read_discriminant, massert]

def reread (s : entry.size.Session) (cur : proto.message.Size) : entry.size.Session :=
  {s with trace := {s.trace with current := cur, target := none}}

def observed (l : entry.resize.Live) (cur : proto.message.Size) (fail : Bool) : entry.resize.Live :=
  {l with term := {l.term with cols := cur.cols, rows := cur.rows, fail}}

def withMarkers (marks : List Recorded) (n : Nat) (d : proto.message.Size) (writes : List V2.Size.Dimensions) :=
  marks ++ writes.map fun _ => ⟨marks.length + 1, n, .Resized d.cols d.rows⟩

def Controlled (s : entry.size.Session) (engine : entry.resize.Session) (l : entry.resize.Live)
    (c limit : Std.Usize) (bytes : List Std.U8) (markers : List Recorded)
    (p : proto.message.ResizeParams) (q : proto.message.SizePolicy) (cur : proto.message.Size)
    (goal : V2.Size.Dimensions) (fail : Bool) : Prop :=
    let old := Sizing.before s
    let first := V2.Size.changes old.current (Sizing.dimensions cur)
    let second := if fail then [] else V2.Size.changes (Sizing.dimensions cur) goal
    let ready := {s with trace := {s.trace with resized := !first.isEmpty}}
    entry.size.validate p = ok (.Ok ()) ∧
    ∃ a b mid d result next input out target final last,
      resize_order.route (initial cur a b) (params p) = ok (a || b,
        {initial cur a b with policy := some q, read := true, report := some (call input)}) ∧
      ready.set_policy q = ok (a, mid) ∧ mid.trace.target = some d ∧
      Sizing.dimensions d = (old.setPolicy (Sizing.policy q)).current ∧
      engine.resize_to d.cols d.rows d.cell_width d.cell_height = ok (!first.isEmpty, result) ∧
      result.body = .Live next ∧
      ({reread mid cur with trace := {(reread mid cur).trace with resized := !second.isEmpty}} :
        entry.size.Session).apply_report input .Resize = ok (b, out) ∧
      out.trace.target = some target ∧ Sizing.dimensions target = goal ∧
      ({result with body := .Live (observed next cur fail)} : entry.resize.Session).resize_to
        target.cols target.rows target.cell_width target.cell_height = ok (!second.isEmpty, final) ∧
      final.body = .Live last ∧
      Reachable c limit bytes (withMarkers (withMarkers markers bytes.length d first) bytes.length target second)
        last.stream ∧
      (l.term.fail = false → fail = false →
        (Sizing.request p).apply old = some (Sizing.proposed out, first ++ second))

theorem policyThenAxes {s : entry.size.Session} {window : entry.size.Live}
    {engine : entry.resize.Session} {l : entry.resize.Live} {c limit bytes markers}
    (opened : s.body = .Live window) (active : s.exited_at = none)
    (fresh : s.trace.target = none) (clean : s.trace.touched = false)
    (live : engine.body = .Live l) (aligned : Resize.current l.term = (Sizing.before s).current)
    (r : Reachable c limit bytes markers l.stream)
    (total : UScalar.inBounds .U64 bytes.length)
    (seq : UScalar.inBounds .U64 (markers.length + 2))
    (room : UScalar.inBounds .Usize
      (markers.length - expired (bytes.length - c.val) limit.val markers + 2))
    (revision : UScalar.inBounds .U64 (engine.revision.val + 2))
    {p : proto.message.ResizeParams} {q : proto.message.SizePolicy}
    (valid : (Sizing.request p).allowed) (policy : p.policy = some q)
    (recompute : ((Sizing.before s).setPolicy (Sizing.policy q)).target ≠ none)
    (cur : proto.message.Size)
    (reading : Sizing.dimensions cur = (if l.term.fail then (Sizing.before s).current
      else ((Sizing.before s).setPolicy (Sizing.policy q)).current))
    {goal} (axes : (Sizing.request p).explicit (Sizing.dimensions cur) = some goal)
    (fail : Bool) :
    Controlled s engine l c limit bytes markers p q cur goal fail := by
  unfold Controlled
  intro old first second ready
  refine ⟨by simp [Sizing.checkResize, Sizing.validation, valid], ?_⟩
  obtain ⟨a, mid, set, selected, called, _, _, _, body, status⟩ :=
    Sizing.setPolicy ready q fresh clean
  change Sizing.proposed mid = old.setPolicy (Sizing.policy q) at selected
  have request : mid.trace.target.map Sizing.dimensions = (old.setPolicy (Sizing.policy q)).target := called
  obtain ⟨d, call1⟩ := Option.ne_none_iff_exists'.mp
    (show mid.trace.target ≠ none by intro h; rw [h] at request; exact recompute request.symm)
  have goal1 : Sizing.dimensions d = (old.setPolicy (Sizing.policy q)).current := by
    have h := congrArg V2.Size.State.current selected
    simpa [Sizing.proposed, Sizing.state, call1] using h
  obtain ⟨result, next, resultBody, run1, rev, saved⟩ :=
    Resize.marker live r total (by scalar_tac) (by scalar_tac) (by scalar_tac) d
  have firstWrites : (if l.term.fail then [] else V2.Size.changes (Resize.current l.term)
      (Sizing.dimensions d)) = first := by
    rw [goal1, aligned]
    unfold first
    rw [reading]
    cases h : l.term.fail <;> simp [old, V2.Size.changes]
  rw [firstWrites] at run1 rev saved
  have one : first.length ≤ 1 := by
    unfold first V2.Size.changes; split <;> simp
  obtain ⟨report, explicit, reportValue⟩ := Sizing.explicitSize p cur
  rw [axes] at reportValue
  obtain ⟨input, inputEq, value⟩ := Option.map_eq_some_iff.mp reportValue
  subst report
  have goal2 : Sizing.dimensions input.size = goal := congrArg V2.Size.Report.dimensions value
  let follow := {result with body := .Live (observed next cur fail)}
  let step := reread mid cur
  have stepBody : step.body = .Live window := body.trans opened
  have nextSeq : UScalar.inBounds .U64 ((withMarkers markers bytes.length d first).length + 1) := by
    simp [withMarkers]; scalar_tac
  have nextRoom : UScalar.inBounds .Usize
      ((withMarkers markers bytes.length d first).length -
        expired (bytes.length - c.val) limit.val (withMarkers markers bytes.length d first) + 1) := by
    simp only [withMarkers, expired, earlier, List.length_append, List.length_map, List.countP_append] at room ⊢
    scalar_tac
  obtain ⟨out, target, b, final, last, apply, chosen, dims, proposed, _, run2, finalBody, history, _⟩ :=
    Resize.reportMarker (s := step) (engine := follow) (l := observed next cur fail)
      stepBody (status.trans active) rfl rfl rfl saved total nextSeq nextRoom (by scalar_tac) input .Resize
  simp only [Sizing.origin, Sizing.report, V2.Size.State.select, goal2] at apply run2 history dims proposed
  obtain ⟨x, action, route⟩ := order p cur a b
  rw [explicit] at action
  obtain rfl := ok_injective action
  simp only [policy, Option.isSome_some, Bool.true_and] at route
  refine ⟨a, b, mid, d, result, next, input, out, target, final, last,
    route, set, call1, goal1, run1, resultBody, apply, chosen, dims, run2, finalBody, history, ?_⟩
  intro yes ok2
  have after : Sizing.before step = old.setPolicy (Sizing.policy q) := by
    have same : Sizing.dimensions cur = (Sizing.proposed mid).current := by
      rw [selected]; simpa [old, yes] using reading
    change Sizing.state mid (Sizing.dimensions cur) = _
    rw [same]; exact selected
  have cEq : (old.setPolicy (Sizing.policy q)).current = Sizing.dimensions cur :=
    congrArg V2.Size.State.current after.symm
  have pol : (Sizing.request p).policy = some (Sizing.policy q) := by simp [Sizing.request, policy]
  simp [V2.Size.Resize.apply, valid, pol, guard, proposed, after, cEq, first, second, ok2,
    axes, V2.Size.State.select]

section Timer
open entry.size

def pushed (p : Pending) : resize_order.Pending :=
  ⟨⟨size p.report.size, p.report.intent, p.report.profile⟩, p.from, p.recorded⟩

theorem arm (s : V2.Size.State) (l : Live) (id : Std.U64) (a : Option Attachment)
    (v : proto.message.Viewport) (left right : List V2.Size.Viewer)
    (found : s.viewers = left ++ (a.map Sizing.viewer).toList ++ right)
    (matchId : ∀ x ∈ a, x.id = id)
    (unique : id.val ∉ (left ++ right).map V2.Size.Viewer.id) :
    let w := V2.Size.Window.mk s (l.pending.map Sizing.pending) l.timer_running
    let (next, schedule) := w.submit id.val (Sizing.report v)
    ∃ dirty updated p,
      entry.size.record a v.size = ok (dirty, updated) ∧
      queue l id v dirty false = ok (⟨some p, true⟩, schedule) ∧
      next = ⟨{s with viewers := left ++ (updated.map Sizing.viewer).toList ++ right},
        some (Sizing.pending p), true⟩ ∧
      resize_order.arm ⟨l.timer_running⟩ none = ok (⟨true⟩,
        if schedule then some (V2.Size.coalesceMillis * 1000000) else none) ∧
      wake ⟨some p, true⟩ = ok (some p, ⟨none, false⟩) := by
  obtain ⟨dirty, updated, p, stored, queued, post⟩ :=
    Sizing.submitted s l id a v left right found matchId unique
  refine ⟨dirty, updated, p, stored, queued, post, ?_, Sizing.consume _⟩
  cases l.timer_running <;>
    simp [resize_order.arm, resize_order.COALESCE, core.time.Duration.from_millis,
      V2.Size.coalesceMillis]

theorem idle (s : V2.Size.State) (l : Live) (empty : l.pending = none) (running flag : Bool) :
    wake l = ok (none, ⟨none, false⟩) ∧
      resize_order.tick ⟨none, flag⟩ none =
        ok ((V2.Size.Window.mk s none l.timer_running).notify running flag, ⟨none, flag⟩) := by
  rw [Sizing.consume, empty]
  exact ⟨rfl, by simp [resize_order.tick, V2.Size.Window.notify]⟩

theorem tick (s : Session) (l : Live) (p : Pending) (h : l.pending = some p)
    (fresh : s.trace.target = none) :
    let w := V2.Size.Window.mk (Sizing.before s) (l.pending.map Sizing.pending) l.timer_running
    let running := s.exited_at.isNone
    let expected : resize_order.proto.message.Viewport :=
      { size := { cols := p.report.size.cols, rows := p.report.size.rows,
                  cell_width := p.report.size.cell_width, cell_height := p.report.size.cell_height }
        intent := p.report.intent
        profile := p.report.profile }
    ∃ rest changed out,
      wake l = ok (some p, rest) ∧ rest.timer_running = false ∧
      ({s with body := .Live rest} : Session).apply_report p.report (.Attachment p.from) =
        ok (changed, out) ∧
      resize_order.tick ⟨none, changed⟩ (some (pushed p)) =
        ok (w.notify running s.trace.resized,
          ⟨some (expected, .Attachment p.from), changed⟩) := by
  intro w running expected
  have decision (a : Bool) :
      resize_order.tick ⟨none, a⟩ (some (pushed p)) =
        ok (a || p.recorded, ⟨some (expected, .Attachment p.from), a⟩) := by
    cases a <;> simp [resize_order.tick, resize_order.Notification.apply_report, read_discriminant,
      resize_order.tick.closure.Insts.CoreOpsFunctionFnOnceTuplePendingBool.call_once, massert, pushed, size, expected]
  cases obs : s.exited_at with
  | none =>
    rw [← obs]
    obtain ⟨rest, c, out, consumed, stopped, act, _, _, dirty⟩ := Sizing.delayed s l p h obs fresh
    refine ⟨rest, c, out, consumed, stopped, act, ?_⟩
    rw [decision, dirty]
    simp [V2.Size.Window.notify, running, obs, w, h, Sizing.pending, Bool.or_comm]
  | some _ =>
    rw [← obs]
    let rest : Live := ⟨none, false⟩
    let out : Session := {s with body := .Live rest}
    refine ⟨rest, false, out, by rw [Sizing.consume, h], rfl, ?_, ?_⟩
    · exact Sizing.exited out rest p.report (.Attachment p.from) rfl
        (show s.exited_at ≠ none by simp [obs])
    · rw [decision]
      simp [V2.Size.Window.notify, running, obs, w, h, Sizing.pending]

end Timer

namespace Example

private def initialSize : proto.message.Size := ⟨80#u16, 24#u16, none, none⟩

private def fixed : entry.size.Session :=
  ⟨⟨initialSize, none, none, false, false⟩, none, .Live ⟨none, false⟩,
    .from [⟨1#u64, some ⟨65#u16, 30#u16⟩, false⟩] (by scalar_tac), .Fixed, none⟩

private def engine (stream : entry.stream.Stream) (failure : Bool) : entry.resize.Live :=
  ⟨⟨⟨80#u16, 24#u16, none, none⟩, 80#u16, 24#u16, failure, none⟩, stream, none⟩

private def cols : proto.message.ResizeParams :=
  ⟨"s", some 88#u16, none, some .Smallest⟩

private def Runs (refuse : Bool) (read : proto.message.Size) (height : Nat)
    (changes : List V2.Size.Dimensions) : Prop :=
  ∃ s, entry.stream.Stream.new 8#usize 2#usize = ok s ∧
    let l := engine s refuse
    Controlled fixed ⟨.Live l, (), 0#u64⟩ l 8#usize 2#usize [] [] cols .Smallest read
      ⟨88, height⟩ false ∧
    V2.Size.changes ⟨80, 24⟩ (Sizing.dimensions read) ++
      V2.Size.changes (Sizing.dimensions read) ⟨88, height⟩ = changes

theorem twoRequests :
    Runs false ⟨65#u16, 30#u16, none, none⟩ 30 [⟨65, 30⟩, ⟨88, 30⟩] ∧
    Runs true initialSize 24 [⟨88, 24⟩] := by
  obtain ⟨stream, start⟩ := constructSuccess 8#usize 2#usize
  constructor <;> refine ⟨stream, start, ?_, by decide⟩
  all_goals
    apply policyThenAxes (window := ⟨none, false⟩) rfl rfl rfl rfl rfl rfl (Reachable.start start)
    all_goals first | rfl | decide | scalar_tac

end Example

end ResizeControl

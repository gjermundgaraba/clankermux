import Size
open Aeneas Aeneas.Std Result entry entry.resize
namespace Resize

def cell (old new : Option Std.U32) : Option Std.U32 :=
  match new with
  | none => old
  | some n => if n = 0#u32 then none else some n

theorem cellValue (old new : Option Std.U32) :
    (cell old new).map UScalar.val = V2.Size.cell (old.map UScalar.val) (new.map UScalar.val) := by
  cases new with
  | none => rfl
  | some v =>
    by_cases zero : v = 0#u32
    · subst v; rfl
    have h : v.val ≠ 0 := by scalar_tac
    simp [cell, zero, V2.Size.cell]

private theorem overrideCell (old new : Option Std.U32) :
    core.option.Option.map_or P.Insts.CoreOpsFunctionFnOnceTupleU32OptionNonZeroU32
      new old NonZeroU32.new = ok (cell old new) := by
  cases new <;> simp [core.option.Option.map_or, cell, NonZeroU32.new,
    P.Insts.CoreOpsFunctionFnOnceTupleU32OptionNonZeroU32.call_once, apply_ite ok]

private theorem pixels (v : Option Std.U32) :
    core.option.Option.map_or P.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32U32
      v 0#u32 NonZeroU32.get = ok (v.getD 0#u32) := by
  cases v <;> rfl

private theorem changed (a b c d : Std.U16) :
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU16 core.cmp.PartialEqU16 (a, b) (c, d) =
      ok (decide ((⟨a.val, b.val⟩ : V2.Size.Dimensions) ≠ ⟨c.val, d.val⟩)) := by
  simp [Pair.Insts.CoreCmpPartialEqPair.ne]
  grind

def report (s : SizeReport) (d : proto.message.Size) : SizeReport :=
  ⟨d.cols, d.rows, cell s.cell_width d.cell_width, cell s.cell_height d.cell_height⟩

def attempted (t : Terminal) (d : proto.message.Size) : Terminal :=
  let r := report t.size d
  { t with requested := some (d.cols, d.rows, r.cell_width.getD 0#u32, r.cell_height.getD 0#u32) }

def current (t : Terminal) : V2.Size.Dimensions := ⟨t.cols.val, t.rows.val⟩

theorem resizeTo (s : Session) (l : Live) (live : s.body = .Live l) (d : proto.message.Size) :
    s.resize_to d.cols d.rows d.cell_width d.cell_height =
      (if current l.term = Sizing.dimensions d then
        ok (false, {s with body := .Live {l with term := {l.term with size := report l.term.size d}}})
      else if l.term.fail then
        ok (false, {s with body := .Live {l with term := attempted l.term d}})
      else do
        let stream ← l.stream.add_marker (.Resized d.cols d.rows)
        let rev ← s.revision + 1#u64
        let term := {attempted l.term d with size := report l.term.size d}
        ok (true, {s with body := .Live {l with term, stream}, revision := rev})) := by
  simp only [Session.resize_to, live, Terminal.handler, Terminal.impl.cols, Terminal.impl.rows,
    bind_ok, changed, overrideCell, pixels]
  by_cases same : current l.term = Sizing.dimensions d <;> cases failure : l.term.fail <;>
    simp [current, Sizing.dimensions] at same <;>
    simp [current, Sizing.dimensions, same, failure, report, attempted,
      Terminal.resize, Terminal.handler_mut, core.result.Result.is_err,
      Session.flush_effects, Session.touch, Wake.notify_waiters]
  all_goals split_ifs <;> first | grind | rcases l with ⟨t, stream, _ | ⟨_ | _⟩⟩ <;> simp [ioctl.set_size]

theorem noProcess (s : Session) (h : s.body = .Parked) (d : proto.message.Size) :
    s.resize_to d.cols d.rows d.cell_width d.cell_height = ok (false, s) := by
  simp [Session.resize_to, h]

theorem marker {s : Session} {l : Live} {c limit bytes markers}
    (live : s.body = .Live l) (r : Reachable c limit bytes markers l.stream)
    (total : UScalar.inBounds .U64 bytes.length)
    (seq : UScalar.inBounds .U64 (markers.length + 1))
    (room : UScalar.inBounds .Usize
      (markers.length - expired (bytes.length - c.val) limit.val markers + 1))
    (revision : UScalar.inBounds .U64 (s.revision.val + 1)) (d : proto.message.Size) :
    let goal := Sizing.dimensions d
    let writes := if l.term.fail then [] else V2.Size.changes (current l.term) goal
    ∃ (out : Session) (next : Live), out.body = .Live next ∧
      s.resize_to d.cols d.rows d.cell_width d.cell_height = ok (!writes.isEmpty, out) ∧
      out.revision.val = s.revision.val + writes.length ∧
      Reachable c limit bytes (markers ++ writes.map (fun _ =>
        ⟨markers.length + 1, bytes.length, .Resized d.cols d.rows⟩)) next.stream := by
  intro goal writes
  rw [resizeTo s l live d]
  by_cases same : current l.term = goal
  · have noChange : writes = [] := by simp [writes, same, V2.Size.changes]
    rw [noChange, ite_eq_left same]
    exact ⟨_, _, rfl, rfl, rfl, by simpa using r⟩
  rw [ite_eq_right same]
  cases fail : l.term.fail
  · obtain ⟨stream, add⟩ := markerSuccess r (.Resized d.cols d.rows) total seq room
    obtain ⟨rev, inc, val⟩ := checkedSum s.revision (1#u64) revision rfl
    have changed : writes = [goal] := by simp [writes, fail, same, V2.Size.changes]
    rw [changed]
    simp only [add, inc, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, val, r.add add⟩
  · have refused : writes = [] := by simp [writes, fail]
    rw [refused]
    exact ⟨_, _, rfl, rfl, rfl, by simpa using r⟩

theorem reportMarker {s : entry.size.Session} {window : entry.size.Live}
    {engine : Session} {l : Live} {c limit bytes markers}
    (opened : s.body = .Live window) (active : s.exited_at = none)
    (fresh : s.trace.target = none) (live : engine.body = .Live l)
    (aligned : current l.term = (Sizing.before s).current)
    (r : Reachable c limit bytes markers l.stream)
    (total : UScalar.inBounds .U64 bytes.length)
    (seq : UScalar.inBounds .U64 (markers.length + 1))
    (room : UScalar.inBounds .Usize
      (markers.length - expired (bytes.length - c.val) limit.val markers + 1))
    (revision : UScalar.inBounds .U64 (engine.revision.val + 1))
    (input : proto.message.Viewport) (source : entry.size.Source) :
    let w := V2.Size.Window.mk (Sizing.before s) (window.pending.map Sizing.pending) window.timer_running
    let (selected, targets) := w.apply (Sizing.origin source) (Sizing.report input)
    let writes := if l.term.fail then [] else targets
    ∃ out d changed result next,
      ({s with trace := {s.trace with resized := !writes.isEmpty}} : entry.size.Session).apply_report
        input source = ok (changed, out) ∧
      out.trace.target = some d ∧ Sizing.dimensions d = selected.state.current ∧
      Sizing.proposed out = selected.state ∧ out.body = .Live ⟨none, selected.armed⟩ ∧
      engine.resize_to d.cols d.rows d.cell_width d.cell_height = ok (!writes.isEmpty, result) ∧
      result.body = .Live next ∧
      Reachable c limit bytes (markers ++ writes.map (fun _ =>
        ⟨markers.length + 1, bytes.length, .Resized d.cols d.rows⟩)) next.stream ∧
      changed = (window.pending.any entry.size.Pending.recorded || !writes.isEmpty ||
        decide (w.state.owner ≠ selected.state.owner)) := by
  let w := V2.Size.Window.mk (Sizing.before s) (window.pending.map Sizing.pending) window.timer_running
  let event := w.apply (Sizing.origin source) (Sizing.report input)
  let writes := if l.term.fail then [] else event.2
  let feedback := {s with trace := {s.trace with resized := !writes.isEmpty}}
  obtain ⟨changed, out, d, apply, selected, body, _, call, dims, _, _, dirty⟩ :=
    Sizing.applyReport feedback window input source opened active fresh
  have size : Sizing.dimensions d = event.1.state.current := dims
  obtain ⟨result, next, nextBody, resize, _, history⟩ := marker live r total seq room revision d
  rw [size, aligned] at resize history
  exact ⟨out, d, changed, result, next, apply, call, size, selected, body, resize, nextBody, history, dirty⟩

theorem closeWake {s : entry.size.Session} {window : entry.size.Live} {p : entry.size.Pending}
    {engine : Session} {l : Live} {c limit bytes markers}
    (opened : s.body = .Live window) (active : s.exited_at = none)
    (fresh : s.trace.target = none) (latest : (Sizing.before s).policy = .latest)
    (queued : window.pending = some p)
    (live : engine.body = .Live l) (aligned : current l.term = (Sizing.before s).current)
    (r : Reachable c limit bytes markers l.stream)
    (total : UScalar.inBounds .U64 bytes.length)
    (seq : UScalar.inBounds .U64 (markers.length + 1))
    (room : UScalar.inBounds .Usize
      (markers.length - expired (bytes.length - c.val) limit.val markers + 1))
    (revision : UScalar.inBounds .U64 (engine.revision.val + 1)) :
    let goal := Sizing.dimensions p.report.size
    let writes := if l.term.fail then [] else V2.Size.changes (current l.term) goal
    ∃ closed rest changed out d result next,
      s.remove_attachment p.from = ok closed ∧ closed.body = .Live window ∧
      closed.trace.target = none ∧ entry.size.wake window = ok (some p, rest) ∧
      ({closed with body := .Live rest, trace := {closed.trace with resized := !writes.isEmpty}} :
        entry.size.Session).apply_report p.report (.Attachment p.from) = ok (changed, out) ∧
      out.size_owner = none ∧ out.trace.target = some d ∧ Sizing.dimensions d = goal ∧
      engine.resize_to d.cols d.rows d.cell_width d.cell_height = ok (!writes.isEmpty, result) ∧
      result.body = .Live next ∧
      Reachable c limit bytes (markers ++ writes.map (fun _ =>
        ⟨markers.length + 1, bytes.length, .Resized d.cols d.rows⟩)) next.stream := by
  intro goal writes
  obtain ⟨closed, remove, size, target, _, body, status⟩ := Sizing.close s p.from fresh
  have running : Sizing.running s = true := by simp [Sizing.running, opened, active]
  rw [running] at target size
  have absent : closed.trace.target = none := by
    simpa [V2.Size.State.close, V2.Size.State.target, latest] using target
  have actual : Sizing.before closed = (Sizing.before s).close p.from.val true := by
    simpa only [Sizing.proposed, absent, Option.map_none, Option.getD_none, Sizing.before] using size
  let rest : entry.size.Live := ⟨none, false⟩
  let supplied := {closed with body := .Live rest}
  have ready : Sizing.before supplied = (Sizing.before s).close p.from.val true := actual
  have same : current l.term = (Sizing.before supplied).current := by
    rw [ready]; simpa [V2.Size.State.close, V2.Size.State.target, latest] using aligned
  obtain ⟨out, d, changed, result, next, run, call, dims, selected, _, resize, nextBody, history, _⟩ :=
    reportMarker (s := supplied) (window := rest) rfl (status.trans active) absent live same
      r total seq room revision p.report (.Attachment p.from)
  let chosen := (Sizing.before supplied).select (.viewer p.from.val) goal
  have fromClose : chosen.current = goal ∧ chosen.owner = none := by
    unfold chosen
    rw [ready]
    exact V2.Size.afterClose (Sizing.before s) (Sizing.pending p) latest
  have owner : out.size_owner = none := by
    have h := (congrArg V2.Size.State.owner selected).trans fromClose.2
    exact Option.map_eq_none_iff.mp h
  have eq : V2.Size.changes (Sizing.before supplied).current chosen.current =
      V2.Size.changes (current l.term) goal := by rw [fromClose.1, same]
  simp only [Sizing.origin, Sizing.report] at run resize history
  unfold chosen goal at eq
  rw [eq] at run resize history
  exact ⟨closed, rest, changed, out, d, result, next, remove, body.trans opened,
    absent, by rw [Sizing.consume, queued], run, owner, call, dims.trans fromClose.1, resize, nextBody, history⟩

namespace Example

private def old : proto.message.Size := ⟨80#u16, 24#u16, none, none⟩

private def viewer (l : entry.size.Live) (d : proto.message.Size) : entry.size.Session :=
  ⟨⟨old, none, none, false, false⟩, none, .Live l,
    .from [⟨5#u64, some ⟨d.cols, d.rows⟩, false⟩] (by scalar_tac), .Latest, some 5#u64⟩

private def engine (s : entry.stream.Stream) : Live :=
  let term : Terminal := ⟨⟨80#u16, 24#u16, none, none⟩, 80#u16, 24#u16, false, none⟩
  ⟨term, s, some ⟨true⟩⟩

private def Sent (input : proto.message.Size) (count : Nat) : Prop :=
  ∃ l closed rest p stream changed out d result next,
    entry.size.queue ⟨none, false⟩ 5#u64 ⟨input, none, none⟩ true false = ok (l, true) ∧
    (viewer l input).remove_attachment 5#u64 = ok closed ∧ closed.body = .Live l ∧
    entry.size.wake l = ok (some p, rest) ∧
    ({closed with body := .Live rest, trace := {closed.trace with resized := decide (count = 1)}} :
      entry.size.Session).apply_report p.report (.Attachment p.from) = ok (changed, out) ∧
    out.size_owner = none ∧ out.trace.target = some d ∧ Sizing.dimensions d = Sizing.dimensions input ∧
    entry.stream.Stream.new 8#usize 1#usize = ok stream ∧
    (Session.mk (.Live (engine stream)) () 0#u64).resize_to d.cols d.rows d.cell_width d.cell_height =
      ok (decide (count = 1), result) ∧ result.body = .Live next ∧ next.stream.latest_seq.val = count

private theorem sent (d : proto.message.Size) :
    Sent d (V2.Size.changes (Sizing.dimensions old) (Sizing.dimensions d)).length := by
  obtain ⟨stream, start⟩ := constructSuccess 8#usize 1#usize
  let p : entry.size.Pending := ⟨⟨d, none, none⟩, 5#u64, true⟩
  let l : entry.size.Live := ⟨some p, true⟩
  let w : Session := ⟨.Live (engine stream), (), 0#u64⟩
  obtain ⟨closed, rest, changed, out, target, result, next, remove, body, _, wake, run,
    owner, call, dims, resize, nextBody, history⟩ := closeWake
    (s := viewer l d) (window := l) (p := p) (engine := w) (l := engine stream)
    rfl rfl rfl rfl rfl rfl rfl (Reachable.start start)
    (by scalar_tac) (by scalar_tac) (by simp only [List.length_nil, Nat.zero_sub]; scalar_tac) (by scalar_tac)
  have count := (historyMarkers history).2.1
  have length : current (engine stream).term = Sizing.dimensions old := rfl
  have feedback : ∀ a b, (!(V2.Size.changes a b).isEmpty) = decide ((V2.Size.changes a b).length = 1) :=
    fun a b => by unfold V2.Size.changes; split <;> simp
  simp only [show (engine stream).term.fail = false from rfl, Bool.false_eq_true, ↓reduceIte,
    length, feedback, List.length_append, List.length_map, List.length_nil, Nat.zero_add] at run resize count
  refine ⟨l, closed, rest, p, stream, changed, out, target, result, next, ?_, remove, body,
    wake, run, owner, call, dims, start, resize, nextBody, count⟩
  simp [entry.size.queue, core.option.Option.take, l, p]

theorem afterClose :
    Sent ⟨90#u16, 30#u16, none, none⟩ 1 ∧ Sent old 0 := by
  exact ⟨sent _, sent _⟩
end Example
end Resize

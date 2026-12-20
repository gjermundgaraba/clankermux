import StreamProof
import V2.Activation

open Aeneas Aeneas.Std Result entry.activation StreamProof V2.Activation
open alloc.vec

namespace ActivationProof

theorem initial (registry : Registry) (id : Std.U64) (channel : Std.U32)
    (resume : Option entry.proto.message.StreamCursor) :
    ∃ limit, entry.activation.begin registry id channel resume =
      ok (⟨id, channel, false, false, limit, ⟨0#u64, 0#u64⟩, none, none, false, Vec.new _⟩, resume) ∧
      limit.val = min registry.config.limits.max_frame.val Std.Usize.max := by
  obtain ⟨limit, call, value⟩ := markerCap registry.config.limits.max_frame
  exact ⟨limit, by simp [entry.activation.begin, call], value⟩

def status := V2.Status.ofObservation true

theorem lastViewer (s : Session) :
    let state := match s.body with
      | .Live _ => status s.exited_at
      | .Parked _ => V2.Status.ofObservation false s.exited_at
    last s = ok (parkCandidate state s.attached.val.length) := by
  obtain ⟨stamp, body, viewers⟩ := s
  by_cases empty : viewers.val.length = 0
  all_goals
    cases stamp <;> cases body <;> simp [last, Vec.is_empty, empty, parkCandidate, status, V2.Status.ofObservation, Session.status,
      entry.proto.message.Status.Insts.CoreCmpPartialEqStatus.eq, entry.proto.message.Status.read_discriminant]

theorem parked (t : Task) (stamp : Option String) (viewers : Vec Std.U64) :
    t.after ⟨stamp, .Parked (), viewers⟩ (Vec.new _) = ok (.Idle, t) := by
  simp [Task.after, Session.live]

private theorem push (v : Vec Effect) (x : Effect) (space : v.val.length < Std.Usize.max) :
    ∃ out, v.push x = ok out ∧ out.val = v.val ++ [x] := by
  have h := v.push_spec x space
  cases eq : v.push x <;> simp_all

def notice (complete pending : Bool) : List Effect :=
  if note complete pending then [.Store true .Release] else []

theorem finished (t : Task) (space : t.log.val.length < Std.Usize.max) :
    ∃ out, t.note_finished = ok {t with log := out} ∧
      out.val = t.log.val ++ notice t.complete t.snapshot.isSome := by
  cases t
  rename_i _ _ _ _ _ _ snapshot _ complete log
  cases complete
  · exact ⟨log, by simp [Task.note_finished], by simp [notice, note]⟩
  cases snapshot
  · obtain ⟨out, call, value⟩ := push log (.Store true .Release) space
    exact ⟨out, by simp [Task.note_finished, core.option.Option.is_none, call], value⟩
  · exact ⟨log, by simp [Task.note_finished, core.option.Option.is_none],
      by simp [notice, note]⟩

theorem chunk (t : Task) (sent total : Std.Usize) (pending : t.snapshot = some ())
    (space : t.log.val.length < Std.Usize.max) :
    let next := if sent.val = total.val then none else t.snapshot
    ∃ out, t.commit_chunk sent total = ok {t with snapshot := next, log := out} ∧
      out.val = t.log.val ++ notice t.complete next.isSome := by
  by_cases last : sent.val = total.val
  · obtain ⟨out, call, seen⟩ := finished {t with snapshot := none} space
    refine ⟨out, ?_, by simpa [last] using seen⟩
    simp [Task.commit_chunk, UScalar.eq_of_val_eq last, call]
  · have different : sent ≠ total := fun h => last (by rw [h])
    refine ⟨t.log, ?_, by simp [last, pending, notice, note]⟩
    simp [Task.commit_chunk, last, different]

theorem attempts (t : Task) (frames : Vec entry.Trace)
    (room : t.log.val.length + frames.val.length ≤ Std.Usize.max) :
    ∃ out, Task.after_loop frames t = ok {t with log := out} ∧
      out.val = t.log.val ++ frames.val.map Effect.Send := by
  suffices ∀ (xs : List entry.Trace) (t : Task) (fit : xs.length ≤ Std.Usize.max),
      t.log.val.length + xs.length ≤ Std.Usize.max →
      ∃ out, Task.after_loop (Vec.from xs fit) t = ok {t with log := out} ∧
        out.val = t.log.val ++ xs.map Effect.Send by
    simpa using this frames.val t frames.property room
  intro xs
  unfold Task.after_loop
  induction xs with
  | nil =>
    intro t _ _
    refine ⟨t.log, ?_, by simp⟩
    rw [loop.eq_1]
    have step : into_iter.IteratorIntoIter.next (Vec.from ([] : List entry.Trace) (by simp)) =
        ok (none, (Vec.from [] (by simp) : into_iter.IntoIter entry.Trace)) := rfl
    simp [Task.after_loop.body, step, into_iter.IntoIter]
  | cons x xs ih =>
    intro t fit room
    simp only [List.length_cons] at room
    obtain ⟨next, pushed, app⟩ := push t.log (.Send x) (by omega)
    obtain ⟨out, run, value⟩ := ih {t with log := next} (by omega) (by simp [app]; omega)
    refine ⟨out, ?_, by simp [value, app]⟩
    have step : Task.after_loop.body (Vec.from (x :: xs) fit) t =
        ok (.cont (Vec.from xs (by omega), {t with log := next})) := by
      have get : @into_iter.IteratorIntoIter.next entry.Trace (Vec.from (x :: xs) fit) =
          ok (some x, (Vec.from xs (by omega) : into_iter.IntoIter entry.Trace)) := by
        unfold into_iter.IteratorIntoIter.next
        split
        · contradiction
        · rename_i hd tl eq
          have eq := (Vec.from_val (x :: xs) fit).symm.trans eq
          cases eq
          rfl
      simp [Task.after_loop.body, get, pushed, into_iter.IntoIter]
    rw [loop.eq_1]
    simp [step]
    exact run

def result (n : Nat) : Pull := if n = 0 then .Idle else .Sent

theorem after (s : entry.stream.Stream) (stamp : Option String) (viewers : Vec Std.U64)
    (t : Task) (frames : Vec entry.Trace) (space : t.log.val.length + frames.val.length < Std.Usize.max) :
    let complete := done (status stamp) s.latest_seq.val (cursor t.cursor)
    ∃ out, t.after ⟨stamp, .Live ⟨s⟩, viewers⟩ frames =
      ok (result frames.val.length, {t with complete, log := out}) ∧
      out.val = t.log.val ++ notice complete t.snapshot.isSome ++ frames.val.map Effect.Send := by
  intro complete
  obtain ⟨mid, release, seen⟩ := finished {t with complete} (by dsimp; omega)
  obtain ⟨out, run, values⟩ := attempts {t with complete, log := mid} frames (by
    simp only [seen, List.length_append, notice]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega)
  refine ⟨out, ?_, by simp [values, seen]⟩
  have marker : decide (t.cursor.marker = s.latest_seq) =
      (t.cursor.marker.val == s.latest_seq.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩
  cases stamp <;>
    simp [Task.after, Session.live, Session.status, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, entry.proto.message.Status.Insts.CoreCmpPartialEqStatus.eq,
      entry.proto.message.Status.read_discriminant,
      entry.stream.Stream.impl.latest_seq, Vec.is_empty, IntoIteratorVec.into_iter, marker,
      result, ite_not, into_iter.IntoIter] <;>
    simp [complete, status, V2.Status.ofObservation, done, cursor, show (V2.Status.exited != V2.Status.running) = true by decide]
      at release run ⊢ <;> simp [release, run] <;> split <;> rfl

def action (ch : Std.U32) : Effect → Option Action
  | .Store true .Release => some .finished
  | .Store .. => none
  | .Send frame => (event ch frame).map .send

theorem actions {frames : List entry.Trace} {events : List V2.StreamEvent} {ch}
    (paired : frames.map (event ch) = events.map some) (complete pending : Bool) :
    (notice complete pending ++ frames.map Effect.Send).map (action ch) =
      (afterPull complete pending events).map some := by
  have sends := congrArg (List.map (Option.map Action.send)) paired
  simp only [List.map_map, Function.comp_def, Option.map_some] at sends
  unfold notice afterPull
  split <;> simp [action, List.map_map, Function.comp_def, sends]

private theorem count {limit start finish events}
    (tracked : V2.track limit start events = some finish) :
    start.offset + start.marker + events.length ≤ finish.offset + finish.marker := by
  induction events generalizing start with
  | nil =>
    simp only [V2.track, Option.some.injEq] at tracked
    simp [tracked]
  | cons e rest ih =>
    cases e <;> simp only [V2.track] at tracked <;> split at tracked <;> try contradiction
    all_goals
      have h := ih tracked
      simp only [List.length_cons] at *
      omega

def post (t : Task) (y : entry.Task) : Task :=
  {t with channel := y.channel, max_frame := y.max_frame, cursor := y.cursor, log := Vec.new _}

theorem served {s c l xs ms split x y n} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (bounds : Finality.Bounds c l xs ms x)
    (start : (history xs ms).Genuine (cursor x.task.cursor))
    (input : frameInput (withSplit s split) x.task.cursor.marker = ok x.pending)
    (fresh : x.frames.val = []) (run : BatchRun (withSplit s split) x y n)
    (stamp : Option String) (viewers : Vec Std.U64) (t : Task) :
    let h := history xs ms
    let stage := post t y.task
    let complete := done (status stamp) h.markers.length (cursor y.task.cursor)
    ∃ events out,
      h.Serves x.task.max_frame.val x.budget.val (cursor x.task.cursor) events (cursor y.task.cursor) ∧
      y.frames.val.map (event x.task.channel) = events.map some ∧
      stage.after ⟨stamp, .Live ⟨withSplit s split⟩, viewers⟩ y.frames =
        ok (result events.length, {stage with complete, log := out}) ∧
      out.val.map (action x.task.channel) =
        (afterPull complete stage.snapshot.isSome events).map some := by
  intro h stage complete
  obtain ⟨events, paired, delivered, _, _⟩ := StreamProof.batch r fits bounds start input run
  simp only [fresh, List.length_nil, List.drop_zero] at paired
  have size := congrArg List.length paired
  simp only [List.length_map] at size
  have space : stage.log.val.length + y.frames.val.length < Std.Usize.max := by
    have room := bounds.space
    have records := delivered.aligned.2.1
    have progress := delivered.progress
    have used := count delivered.tracked
    simp only [history, cursor, List.length_map] at records progress used
    change 0 + _ < _
    omega
  obtain ⟨out, call, value⟩ := after (withSplit s split) stamp viewers stage y.frames space
  have latest : (withSplit s split).latest_seq.val = h.markers.length := by
    simpa [withSplit, h, history] using (historyMarkers r).2.1
  rw [latest] at call value
  refine ⟨events, out, delivered, paired, by rw [← size]; exact call, ?_⟩
  rw [value]
  exact actions paired complete stage.snapshot.isSome

theorem hello :
    ∃ s y n pending events out, Reachable (5#usize) (1#usize)
        [104#u8, 101#u8, 108#u8, 108#u8, 111#u8] [⟨1, 5, .Exited (.Code 7#i32)⟩] s ∧
      frameInput (withSplit s 2) (0#u64) = ok pending ∧
      BatchRun (withSplit s 2) ⟨⟨⟨0#u64, 0#u64⟩, 1048576#usize, 7#u32⟩,
        Vec.new _, pending, 65536#usize⟩ y n ∧ cursor y.task.cursor = ⟨5,1⟩ ∧
      V2.StreamExample.ended.Serves 1048576 65536 ⟨0,0⟩ events ⟨5,1⟩ ∧
      let t : Task := ⟨3#u64, 7#u32, false, false, 1048576#usize, y.task.cursor,
        none, some (), false, Vec.new _⟩
      t.after ⟨some "end", .Live ⟨withSplit s 2⟩, Vec.from [3#u64] (by scalar_tac)⟩ y.frames =
        ok (.Sent, {t with complete := true, log := out}) ∧
      out.val.map (action 7#u32) = some .finished :: events.map (some ∘ Action.send) := by
  obtain ⟨s, _, y, n, pending, events, r, _, _, _, input, run, pos, paired, delivery, payload, _⟩ :=
    StreamProof.Example.reconnect
  have len : y.frames.val.length = events.length := by simpa using congrArg List.length paired
  have sent : events.length ≠ 0 := by
    intro h
    simp [List.length_eq_zero_iff.mp h] at payload
  let t : Task := ⟨3#u64, 7#u32, false, false, 1048576#usize, y.task.cursor,
    none, some (), false, Vec.new _⟩
  obtain ⟨out, call, value⟩ := after (withSplit s 2) (some "end")
    (Vec.from [3#u64] (by scalar_tac)) t y.frames (by
      have bound := count delivery.tracked
      change 0 + 0 + events.length ≤ 5 + 1 at bound
      change 0 + _ < _
      scalar_tac)
  have last : (withSplit s 2).latest_seq.val = 1 := (historyMarkers r).2.1
  have doneNow : done (status (some "end")) (withSplit s 2).latest_seq.val (cursor t.cursor) =
      true := by rw [last, show cursor t.cursor = _ from pos]; decide
  rw [doneNow, len, result, ite_eq_right sent] at call
  rw [doneNow] at value
  refine ⟨s, y, n, pending, events, out, r, input, run, pos, delivery, call, ?_⟩
  rw [value]
  have sends := actions paired true false
  simp [t, afterPull, note, List.map_map] at sends ⊢
  exact sends

end ActivationProof

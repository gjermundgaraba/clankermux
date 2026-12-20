import Batch
import Reconnect
import V2.Finality

open Aeneas Aeneas.Std Result entry.stream
namespace Finality

def marker : MarkerKind → V2.StreamFrame
  | .Exited _ => .exited
  | .Resized .. => .resized

def project (ch : Std.U32) : entry.Trace → Option V2.StreamFrame
  | .Output c .. => if c = ch then some .output else none
  | .Json .Exited c (.Exited _) => if c = ch then some .exited else none
  | .Json .Resized c (.Resized _) => if c = ch then some .resized else none
  | _ => none

def Running (ms : List Recorded) : Prop :=
  ∀ m ∈ ms, ∀ e, m.kind ≠ .Exited e

def Legal (xs : List Std.U8) (ms : List Recorded) : Prop :=
  ∀ m ∈ ms, ∀ e, m.kind = .Exited e → m.offset = xs.length ∧ m.seq = ms.length

def Finished (xs : List Std.U8) (ms : List Recorded) (t : entry.Task) : Prop :=
  ¬ Running ms ∧ t.cursor.offset.val = xs.length ∧ t.cursor.marker.val = ms.length

structure Bounds (c l : Std.Usize) (xs : List Std.U8) (ms : List Recorded) (x : BatchState) : Prop where
  retained : Retained c l xs ms x.task.cursor.offset.val x.task.cursor.marker.val
  frame : 8 < x.task.max_frame.val
  room : UScalar.inBounds .U64 (x.task.cursor.offset.val + x.budget.val)
  space : x.frames.val.length + (ms.length - x.task.cursor.marker.val) +
    min (xs.length - x.task.cursor.offset.val) x.budget.val < Std.Usize.max

private theorem projectMarker (ch : Std.U32) (m : Marker) :
    project ch (descriptor ch m) = some (marker m.kind) := by
  cases h : m.kind <;> simp [project, descriptor, marker, h]

private theorem classify {xs ms b} (legal : Legal xs ms) (hi : b ≤ xs.length)
    (due later : List Marker) (chain : Chain ms.length (due ++ later))
    (seen : ∀ m ∈ due, record m ∈ ms) (atByte : ∀ m ∈ due, m.offset.val ≤ b) :
    let phase := V2.run .streaming (due.map (fun m => marker m.kind))
    phase = some .streaming ∨ phase = some .exited ∧ ¬ Running ms ∧ b = xs.length ∧ later = [] := by
  induction due with
  | nil => exact .inl rfl
  | cons m rest ih =>
    simp only [List.cons_append, Chain] at chain
    have head := seen m (by simp)
    cases kind : m.kind with
    | Resized cols rows =>
      simpa [kind, V2.run, V2.step, marker] using
        ih chain.2 (fun x hx => seen x (by simp [hx])) (fun x hx => atByte x (by simp [hx]))
    | Exited status =>
      have exit : (record m).kind = .Exited status := kind
      obtain ⟨offset, number⟩ := legal _ head _ exit
      have le := atByte m (by simp)
      simp only [record] at offset number
      have len := chain.1.2
      rw [List.length_append] at len
      have r : rest = [] := List.length_eq_zero_iff.mp (by omega)
      exact .inr ⟨by simp [kind, r, marker, V2.run, V2.step],
        fun running => running _ head _ exit, by omega, List.length_eq_zero_iff.mp (by omega)⟩

theorem turnFinality {s c l xs ms cut x more y} (r : Reachable c l xs ms s)
    (legal : Legal xs ms) (fits : UScalar.inBounds .U64 xs.length)
    (bounds : Bounds c l xs ms x)
    (input : frameInput (withSplit s cut) x.task.cursor.marker = ok x.pending)
    (run : Turn (withSplit s cut) x more y) :
    ∃ fresh obs, y.frames.val = x.frames.val ++ fresh ∧
      fresh.map (project x.task.channel) = obs.map some ∧ y.task.channel = x.task.channel ∧
      (Finished xs ms x.task → fresh = [] ∧ Finished xs ms y.task) ∧
      (V2.run .streaming obs = some .streaming ∨
        V2.run .streaming obs = some .exited ∧ Finished xs ms y.task ∧ y.pending = [] ∧ more = false) ∧
      (more = true → Bounds c l xs ms y ∧
        frameInput (withSplit s cut) y.task.cursor.marker = ok y.pending) := by
  obtain ⟨retained, frame, room, space⟩ := bounds
  obtain ⟨due, later, go, fs, left, pos, seq, extra, start, history, le, _, step, pushed,
      number, progress, bound, _, chain, result⟩ :=
    retainedTurn r fits cut x.task x.budget x.frames retained frame
      (by unfold UScalar.inBounds at room ⊢; omega) (by omega)
  have same := ok_injective (input.symm.trans start)
  rw [Turn, same, step] at run
  rcases y with ⟨task, frames, pending, budget⟩
  dsimp only at run
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := (ok_injective run).symm
  have seen (m : Marker) (hm : m ∈ due) : record m ∈ ms := by
    apply List.mem_of_mem_drop (i := x.task.cursor.marker.val)
    rw [← history]
    exact List.mem_map_of_mem (List.mem_append_left later hm)
  have observed := classify legal retained.hi due later chain seen le
  have len := congrArg List.length history
  rw [List.length_map, List.length_append, List.length_drop] at len
  have valid := retained.valid
  let tags := due.map (fun m => marker m.kind)
  have paired : (due.map (descriptor x.task.channel)).map (project x.task.channel) = tags.map some := by
    simp [tags, List.map_map, Function.comp_def, projectMarker]
  by_cases stop : x.task.cursor.offset.val = xs.length ∨ x.budget.val = 0
  · rw [ite_eq_left stop] at result
    obtain ⟨rfl, rfl, _, rfl⟩ := result
    refine ⟨_, tags, by simpa using pushed, paired, rfl, ?_, ?_, by simp⟩
    · rintro ⟨ended, atEnd, last⟩
      have empty : due = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨by simp [empty], ended, atEnd, by dsimp; omega⟩
    · rcases observed with h | ⟨h, ended, atEnd, last⟩
      · exact .inl h
      · exact .inr ⟨h, ⟨ended, atEnd, by dsimp; rw [last] at len; simp at len; omega⟩, last, rfl⟩
  · rw [ite_eq_right stop] at result
    obtain ⟨rfl, positive, move, debit, fst, snd, rfl, _⟩ := result
    have noExit : V2.run .streaming tags = some .streaming :=
      observed.resolve_right fun ⟨_, _, atEnd, _⟩ => stop (.inl atEnd)
    refine ⟨_, tags ++ [.output], by simpa using pushed, ?_, rfl, ?_, .inl ?_, fun _ => ?_⟩
    · simp [List.map_append, paired, project]
    · exact fun ⟨_, h, _⟩ => False.elim (stop (.inl h))
    · rw [V2.run_append, noExit]; rfl
    · have next : Retained c l xs ms pos.val seq.val :=
        ⟨by omega, by omega, retained.lo.trans progress, retained.kept.trans (by omega)⟩
      have length : fs.val.length = x.frames.val.length + due.length + 1 := by simp [pushed, Nat.add_assoc]
      refine ⟨⟨next, frame, ?_, ?_⟩, ?_⟩
      · dsimp
        rw [show pos.val + left.val = x.task.cursor.offset.val + x.budget.val by
          unfold byteCount at move debit; omega]
        exact room
      · dsimp
        omega
      · obtain ⟨rest, _, read, exactRest, _⟩ := retainedMarkers r cut pos seq next
        have tail : later.map record = ms.drop seq.val := by
          rw [number, ← List.drop_drop, ← history, List.map_append,
            ← List.length_map (f := record) («as» := due), List.drop_left]
        have eq := List.map_injective_iff.mpr recordInjective (exactRest.trans tail.symm)
        simp [frameInput, read, (iteratorView _).1, eq]

theorem batchFinality {s c l xs ms cut x y n} (r : Reachable c l xs ms s)
    (legal : Legal xs ms) (fits : UScalar.inBounds .U64 xs.length)
    (bounds : Bounds c l xs ms x)
    (input : frameInput (withSplit s cut) x.task.cursor.marker = ok x.pending)
    (run : BatchRun (withSplit s cut) x y n) :
    ∃ fresh obs, y.frames.val = x.frames.val ++ fresh ∧
      fresh.map (project x.task.channel) = obs.map some ∧ y.task.channel = x.task.channel ∧
      (Finished xs ms x.task → fresh = [] ∧ Finished xs ms y.task) ∧
      (V2.run .streaming obs = some .streaming ∨
        V2.run .streaming obs = some .exited ∧ Finished xs ms y.task ∧ y.pending = []) := by
  induction run with
  | stop turn =>
    obtain ⟨fs, obs, out, tags, ch, idle, phase, _⟩ := turnFinality r legal fits bounds input turn
    exact ⟨_, _, out, tags, ch, idle, phase.imp_right fun ⟨h, done, empty, _⟩ => ⟨h, done, empty⟩⟩
  | more turn _ ih =>
    obtain ⟨fs, a, out, tags, ch, idle, phase, more⟩ := turnFinality r legal fits bounds input turn
    have streaming := phase.resolve_right fun ⟨_, _, _, h⟩ => by contradiction
    obtain ⟨next, pending⟩ := more rfl
    obtain ⟨gs, b, out', tags', ch', idle', phase'⟩ := ih next pending
    refine ⟨fs ++ gs, a ++ b, by simp [out', out], ?_, ch'.trans ch, ?_, ?_⟩
    · rw [ch] at tags'
      rw [List.map_append, List.map_append, tags, tags']
    · intro ended
      obtain ⟨rfl, atEnd⟩ := idle ended
      exact idle' atEnd
    · simpa [V2.run_append, streaming] using phase'

open entry.reconnect

inductive Replay (c l : Std.Usize) :
    entry.stream.Stream → List Std.U8 → List Recorded → entry.Task → List (List entry.Trace) → Prop where
  | stop {s xs ms t} : Replay c l s xs ms t []
  | append {s xs ms t batches chunk u} :
      Running ms → s.append chunk = ok u →
      Replay c l u (xs ++ chunk.val) ms t batches → Replay c l s xs ms t batches
  | mark {s xs ms t batches k u} :
      Running ms → s.add_marker k = ok u →
      Replay c l u xs (ms ++ [⟨ms.length + 1, xs.length, k⟩]) t batches →
      Replay c l s xs ms t batches
  | gap {s xs ms t batches cursor cut u ys ns} :
      UScalar.inBounds .U64 xs.length → Task.gap t ⟨withSplit s cut⟩ = ok Pull.Gap →
      Reconnect.Grows s xs ms u ys ns → Legal ys ns → Session.cursor ⟨⟨u⟩⟩ = ok cursor →
      Replay c l u ys ns {t with cursor} batches → Replay c l s xs ms t batches
  | pull {s xs ms x y n batches cut} :
      UScalar.inBounds .U64 xs.length → Bounds c l xs ms x →
      frameInput (withSplit s cut) x.task.cursor.marker = ok x.pending →
      BatchRun (withSplit s cut) x y n → Replay c l s xs ms y.task batches →
      Replay c l s xs ms x.task (y.frames.val.drop x.frames.val.length :: batches)

theorem admitted {s c l xs ms} {t : entry.Task} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (valid : t.cursor.marker.val ≤ ms.length)
    (resume : resume_session ⟨withSplit s cut⟩ t.cursor = ok true) :
    Retained c l xs ms t.cursor.offset.val t.cursor.marker.val := by
  obtain ⟨_, _, _, actual, _, keep, _⟩ := Reconnect.decisions r fits cut t valid
  obtain ⟨⟨lo, kept⟩, hi⟩ := keep.mp (ok_injective (actual.symm.trans resume))
  exact ⟨hi, valid, lo, kept⟩

theorem noGap {s c l xs ms t} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (done : Finished xs ms t) :
    Task.gap t ⟨withSplit s cut⟩ = ok Pull.Continue := by
  obtain ⟨_, pos, seq⟩ := done
  obtain ⟨_, _, _, _, _, _, gap⟩ := Reconnect.decisions r fits cut t seq.le
  have ready := Reconnect.endReady r
  rw [gap, pos, seq, ite_eq_left ⟨ready.lo, ready.kept⟩]

theorem replayFinality {s c l xs ms t batches} (r : Reachable c l xs ms s)
    (legal : Legal xs ms) (chain : Replay c l s xs ms t batches) :
    ∃ obs, batches.flatten.map (project t.channel) = obs.map some ∧
      V2.validStream obs ∧ (Finished xs ms t → batches.flatten = []) := by
  induction chain with
  | stop => exact ⟨[], rfl, rfl, fun _ => rfl⟩
  | append running write _ ih =>
    obtain ⟨obs, paired, valid, _⟩ :=
      ih (r.append write) (fun m hm e eq => False.elim (running m hm e eq))
    exact ⟨obs, paired, valid, fun ended => False.elim (ended.1 running)⟩
  | mark running write _ ih =>
    have next := r.add write
    obtain ⟨obs, paired, valid, _⟩ := ih next (by
      intro m hm e eq
      rcases List.mem_append.mp hm with h | h
      · exact False.elim (running m h e eq)
      · obtain rfl := List.mem_singleton.mp h
        simp)
    exact ⟨obs, paired, valid, fun ended => False.elim (ended.1 running)⟩
  | gap fits lost writes sealed _ _ ih =>
    have next := (Reconnect.growth r (Reconnect.endReady r) writes).1
    obtain ⟨obs, paired, valid, _⟩ := ih next sealed
    refine ⟨obs, paired, valid, fun ended => ?_⟩
    rw [noGap r fits _ ended] at lost
    cases ok_injective lost
  | pull fits bounds input run _ ih =>
    obtain ⟨fresh, a, out, paired, ch, idle, phase⟩ := batchFinality r legal fits bounds input run
    obtain ⟨b, paired', valid, idle'⟩ := ih r legal
    rw [ch] at paired'
    rw [List.flatten_cons, out, List.drop_left]
    refine ⟨a ++ b, by rw [List.map_append, List.map_append, paired, paired'], ?_, ?_⟩
    · rcases phase with streaming | ⟨exit, done, _⟩
      · unfold V2.validStream V2.initial at *
        rw [V2.run_append, streaming]
        exact valid
      · rw [idle' done] at paired'
        have empty : b = [] := List.map_eq_nil_iff.mp paired'.symm
        unfold V2.validStream V2.initial
        rw [empty, List.append_nil, exit]
        rfl
    · intro ended
      obtain ⟨rfl, done⟩ := idle ended
      exact idle' done

private theorem finalExit {channel} {frames : List entry.Trace} {obs : List V2.StreamFrame} {before after ch body}
    (paired : frames.map (project channel) = obs.map some) (valid : V2.validStream obs)
    (emitted : frames = before ++ .Json .Exited ch body :: after) :
    after = [] ∧ ∃ pre, obs = pre ++ [.exited] := by
  rw [emitted, List.map_append, List.map_cons] at paired
  obtain ⟨pre, tail, rfl, _, rest⟩ := List.map_eq_append_iff.mp paired.symm
  obtain ⟨f, post, rfl, tag, suffix⟩ := List.map_eq_cons_iff.mp rest
  have exit : f = .exited := by
    cases body <;> by_cases h : ch = channel <;> simp [project, h] at tag
    exact tag
  subst f
  have empty := V2.exitIsFinal valid
  subst post
  exact ⟨List.map_eq_nil_iff.mp suffix.symm, pre, rfl⟩

theorem stoppedAtExit {s c l xs ms cut x more y} (r : Reachable c l xs ms s)
    (legal : Legal xs ms) (fits : UScalar.inBounds .U64 xs.length)
    (bounds : Bounds c l xs ms x)
    (input : frameInput (withSplit s cut) x.task.cursor.marker = ok x.pending)
    (run : Turn (withSplit s cut) x more y) {before after ch body}
    (emitted : y.frames.val.drop x.frames.val.length = before ++ .Json .Exited ch body :: after) :
    after = [] ∧ Finished xs ms y.task ∧ y.pending = [] ∧ more = false := by
  obtain ⟨fresh, obs, out, paired, _, _, phase, _⟩ := turnFinality r legal fits bounds input run
  rw [out, List.drop_left] at emitted
  have valid : V2.validStream obs := by
    unfold V2.validStream V2.initial
    rcases phase with h | ⟨h, _⟩ <;> rw [h] <;> rfl
  obtain ⟨last, pre, rfl⟩ := finalExit paired valid emitted
  refine ⟨last, ?_⟩
  rcases phase with streaming | ⟨_, done⟩
  · rw [V2.run_append] at streaming
    cases h : V2.run .streaming pre with
    | none => simp [h] at streaming
    | some p => cases p <;> simp [h, V2.run, V2.step] at streaming
  · exact done

theorem exitIsFinal {s c l xs ms t batches} (r : Reachable c l xs ms s)
    (legal : Legal xs ms) (chain : Replay c l s xs ms t batches)
    {before after ch body} (emitted : batches.flatten = before ++ .Json .Exited ch body :: after) :
    after = [] := by
  obtain ⟨obs, paired, valid, _⟩ := replayFinality r legal chain
  exact (finalExit paired valid emitted).1

namespace Example

private def task (b a : Std.U64) : entry.Task := ⟨⟨b, a⟩, 1048576#usize, 7#u32⟩

private theorem pullAll {s xs ms} (r : Reachable (2#usize) (2#usize) xs ms s)
    (b a stop last : Std.U64) (ready : Ready (2#usize) (2#usize) xs ms b.val a.val)
    (tiny : xs.length ≤ 3 ∧ ms.length ≤ 2) (endByte : stop.val = xs.length)
    (endMarker : last.val = ms.length) :
    ∃ fs, Consumes (7#u32) 1048576 b.val (xs.drop b.val) (ms.drop a.val) fs ∧
      ∀ rest, Replay (2#usize) (2#usize) s xs ms (task stop last) rest →
        Replay (2#usize) (2#usize) s xs ms (task b a) (fs :: rest) := by
  have hi := ready.hi
  have fits : UScalar.inBounds .U64 xs.length := by simp [UScalar.inBounds]; omega
  have frame : 8 < (task b a).max_frame.val := by simp [task]
  have room : UScalar.inBounds .U64 (b.val + (65536#usize).val) := by simp [UScalar.inBounds]; omega
  have space : (alloc.vec.Vec.new entry.Trace).val.length + (ms.length - a.val) +
      min (xs.length - b.val) (65536#usize).val < Std.Usize.max := by
    have five : 5 < Std.Usize.max := by scalar_tac
    simp
    omega
  obtain ⟨pending, y, n, fs, input, _, run, _, pos, seq, _, ch, limit, _, _, _, out, consumed⟩ :=
    replayBatch r fits 2 (task b a) (65536#usize) (alloc.vec.Vec.new _) ready frame room space
  have atEnd : b.val + min (xs.length - b.val) (65536#usize).val = xs.length := by simp; omega
  have throughEnd : through ms a.val xs.length = ms.drop a.val := by
    exact List.filter_eq_self.mpr fun m h => decide_eq_true ((recordedOrder r).2 m (List.mem_of_mem_drop h))
  simp only [task, atEnd, throughEnd, List.length_drop] at pos seq
  have eq : y.task = task stop last := by
    have valid := ready.valid
    obtain ⟨⟨⟨off, mark⟩, maxFrame, channel⟩, _, _, _⟩ := y
    simp only [task] at pos seq ch limit ⊢
    rw [UScalar.eq_of_val_eq (pos.trans endByte.symm), UScalar.eq_of_val_eq
      (show mark.val = last.val by omega), ch, limit]
  refine ⟨fs, ?_, fun rest tail => ?_⟩
  · have enough : min (xs.length - b.val) (65536#usize).val = (xs.drop b.val).length := by
      rw [List.length_drop]; omega
    simp only [task, atEnd, throughEnd] at consumed
    rw [enough, List.take_length] at consumed
    exact consumed
  · rw [← eq] at tail
    have batch := Replay.pull
      (x := ⟨task b a, alloc.vec.Vec.new _, pending, 65536#usize⟩) fits ⟨ready.retained, frame, room, space⟩ input run tail
    simpa [out] using batch

private def resize := MarkerKind.Resized (90#u16) (24#u16)
private def exit := MarkerKind.Exited (.Code (7#i32))

theorem replayWitness :
    ∃ s first final, entry.stream.Stream.new (2#usize) (2#usize) = ok s ∧
      Replay (2#usize) (2#usize) s [] [] (task (0#u64) (0#u64)) [first, final, []] ∧
      Consumes (7#u32) 1048576 0 [65#u8] [] first ∧
      Consumes (7#u32) 1048576 1 [66#u8] [⟨1, 2, resize⟩, ⟨2, 2, exit⟩] final := by
  obtain ⟨s, init⟩ := constructSuccess (2#usize) (2#usize)
  obtain ⟨u, writeA⟩ := appendSuccess (.start init)
    (Slice.from [65#u8] (by scalar_tac)) (by simp [UScalar.inBounds]) (by scalar_tac)
  have one := Reachable.append (.start init) writeA
  obtain ⟨v, writeB⟩ := appendSuccess one
    (Slice.from [66#u8] (by scalar_tac)) (by simp [UScalar.inBounds])
    (by change UScalar.inBounds .Usize 2; scalar_tac)
  obtain ⟨w, size⟩ := markerSuccess (one.append writeB) resize
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  obtain ⟨z, finish⟩ := markerSuccess ((one.append writeB).add size) exit
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  have two := ((one.append writeB).add size).add finish
  obtain ⟨first, a, stepA⟩ := pullAll one (0#u64) (0#u64) (1#u64) (0#u64)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier]) (by simp) rfl rfl
  obtain ⟨final, b, stepB⟩ := pullAll two (1#u64) (0#u64) (2#u64) (2#u64)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier]) (by simp) rfl rfl
  obtain ⟨last, empty, again⟩ := pullAll two (2#u64) (2#u64) (2#u64) (2#u64)
    (Reconnect.endReady two) (by simp) rfl rfl
  have nil : last = [] := by
    change Consumes _ _ _ [] [] last at empty
    have noFrames {b frames} (h : Consumes (7#u32) 1048576 b [] [] frames) : frames = [] := by
      generalize hc : ([] : List Std.U8) = bs at h
      cases h with
      | done => rfl
      | output left right pos =>
        have := congrArg List.length hc
        rw [List.length_append, List.length_nil] at this
        omega
    exact noFrames empty
  subst last
  refine ⟨s, first, final, init, .append (by simp [Running]) writeA (stepA _
    (.append (by simp [Running]) writeB (.mark (by simp [Running]) size
    (.mark (by simp [Running, resize]) finish (stepB _ (again _ .stop)))))), a, b⟩

theorem resumeWitness :
    let output := [65#u8, 66#u8]
    let size : Recorded := ⟨1, 1, resize⟩
    let endAt : Recorded := ⟨2, 2, exit⟩
    ∃ s before after,
      Reachable 2#usize 2#usize output [size] s ∧
      Replay 2#usize 2#usize s output [size] (task 1#u64 0#u64) [before] ∧
      Replay 2#usize 2#usize s output [size] (task 1#u64 1#u64) [after] ∧
      Consumes 7#u32 1048576 1 [66#u8] [size, endAt] before ∧
      Consumes 7#u32 1048576 1 [66#u8] [endAt] after := by
  intro output size endAt
  obtain ⟨s, init⟩ := constructSuccess (2#usize) (2#usize)
  obtain ⟨u, writeA⟩ := appendSuccess (.start init)
    (Slice.from [65#u8] (by scalar_tac)) (by simp [UScalar.inBounds]) (by scalar_tac)
  have one := Reachable.append (.start init) writeA
  obtain ⟨v, resized⟩ := markerSuccess one resize
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  obtain ⟨w, writeB⟩ := appendSuccess (one.add resized)
    (Slice.from [66#u8] (by scalar_tac)) (by simp [UScalar.inBounds])
    (by change UScalar.inBounds .Usize 2; scalar_tac)
  have ready : Reachable 2#usize 2#usize output [size] w := (one.add resized).append writeB
  obtain ⟨z, finish⟩ := markerSuccess ready exit
    (by simp [UScalar.inBounds, output]) (by simp [UScalar.inBounds])
    (by simp [expired, earlier, size, output]; scalar_tac)
  have full : Reachable 2#usize 2#usize output [size, endAt] z := ready.add finish
  obtain ⟨before, earlierBytes, first⟩ := pullAll full 1#u64 0#u64 2#u64 2#u64
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier, size, endAt, output])
    (by simp [output]) rfl rfl
  obtain ⟨after, laterBytes, second⟩ := pullAll full 1#u64 1#u64 2#u64 2#u64
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier, size, endAt, output])
    (by simp [output]) rfl rfl
  have running : Running [size] := by simp [Running, size, resize]
  exact ⟨_, _, _, ready, .mark running finish (first _ .stop),
    .mark running finish (second _ .stop), earlierBytes, laterBytes⟩

theorem afterGap :
    let all := [65#u8, 66#u8, 67#u8]
    let start := task (0#u64) (0#u64)
    ∃ s cut fs, Reachable (2#usize) (2#usize) all [] s ∧
      Task.gap start ⟨withSplit s 0⟩ = ok Pull.Gap ∧
      s.add_marker resize = ok cut ∧ Session.cursor ⟨⟨cut⟩⟩ = ok ⟨3#u64, 1#u64⟩ ∧
      Replay (2#usize) (2#usize) s all [] start [fs] ∧
      Consumes (7#u32) 1048576 3 [] [⟨2, 3, exit⟩] fs := by
  obtain ⟨empty, init⟩ := constructSuccess (2#usize) (2#usize)
  obtain ⟨s, put⟩ := appendSuccess (.start init)
    (Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)) (by simp [UScalar.inBounds])
    (by change UScalar.inBounds .Usize 3; scalar_tac)
  have r := Reachable.append (.start init) put
  let start := task (0#u64) (0#u64)
  have fits : UScalar.inBounds .U64 [65#u8, 66#u8, 67#u8].length := by simp [UScalar.inBounds]
  obtain ⟨_, _, _, _, _, _, gap⟩ := Reconnect.decisions r fits 0 start (by simp [start, task])
  rw [ite_eq_right (by simp [start, task])] at gap
  obtain ⟨cut, size⟩ := markerSuccess r resize fits (by simp [UScalar.inBounds]) (by scalar_tac)
  obtain ⟨⟨b, a⟩, cursor, pos, mark⟩ := Reconnect.liveCursor (r.add size) fits
  have beq : b = 3#u64 := UScalar.eq_of_val_eq pos
  have aeq : a = 1#u64 := UScalar.eq_of_val_eq mark
  subst b a
  obtain ⟨z, finish⟩ := markerSuccess (r.add size) exit fits
    (by simp [UScalar.inBounds]) (by simp [expired, earlier]; scalar_tac)
  obtain ⟨fs, consume, next⟩ := pullAll ((r.add size).add finish) (3#u64) (1#u64) (3#u64) (2#u64)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [expired, earlier]) (by simp) rfl rfl
  exact ⟨s, cut, fs, r, gap, size, cursor,
    .gap fits gap (.add .refl size) (by simp [Legal, resize]) cursor
      (.mark (by simp [Running, resize]) finish (next _ .stop)), consume⟩

open FrameExample

theorem overdue :
    ∃ s, Reachable (8#usize) (4#usize) bytes markers s ∧ Legal bytes markers ∧
      ¬ Aligned bytes markers 13 0 ∧
      resume_session ⟨withSplit s 3⟩ ⟨13#u64, 0#u64⟩ = ok true ∧
      Replay (8#usize) (4#usize) s bytes markers (task (13#u64) (0#u64))
        [(resizes ++ [third, last]).map (descriptor (7#u32))] := by
  obtain ⟨s, r⟩ := history
  have legal : Legal bytes markers := by
    simp [Legal, bytes, markers, resizes, record, third, last]
  have late : ¬ Aligned bytes markers 13 0 := by
    intro h
    have := h.unseen
    simp [markers, resizes, record, third, last] at this
  let t := task (13#u64) (0#u64)
  have fits : UScalar.inBounds .U64 bytes.length := by simp [bytes, UScalar.inBounds]
  obtain ⟨_, _, _, resume, _, keep, _⟩ := Reconnect.decisions r fits 3 t (by simp [t, task])
  rw [keep.mpr (by simp [t, task, markers, bytes, resizes, record, third, last, expired, earlier])] at resume
  let x : BatchState := ⟨t, alloc.vec.Vec.new _, resizes ++ [third, last], 65536#usize⟩
  have bounds : Bounds (8#usize) (4#usize) bytes markers x := by
    refine ⟨admitted (t := t) r fits 3 (by simp [t, task]) resume, ?_, ?_, ?_⟩ <;>
      simp [x, t, task, markers, bytes, resizes, UScalar.inBounds]
    scalar_tac
  obtain ⟨due, later, more, fs, left, pos, seq, extra, start, history, _, future, step, pushed,
      _, _, _, _, _, result⟩ :=
    retainedTurn r fits 3 t x.budget x.frames bounds.retained bounds.frame
      (by simp [x, t, task, UScalar.inBounds]) (by simp [x, t, task, markers, resizes]; scalar_tac)
  change (due ++ later).map record = (resizes ++ [third, last]).map record at history
  have same := List.map_injective_iff.mpr recordInjective history
  have empty : later = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    have bound := (recordedOrder r).2 (record m) (by
      rw [markers, ← history]
      exact List.mem_map_of_mem (List.mem_append_right due hm))
    have lt := future m hm
    simp [bytes, record] at bound
    simp [t, task] at lt
    omega
  subst later
  rw [List.append_nil] at same
  subst due
  rw [ite_eq_left (Or.inl (by simp [t, task, bytes]))] at result
  obtain ⟨rfl, _, _, rfl⟩ := result
  let y : BatchState := ⟨{t with cursor := ⟨pos, seq⟩}, fs, [], left⟩
  have run : BatchRun (withSplit s 3) x y 1 := .stop step
  have replay := Replay.pull fits bounds start run .stop
  exact ⟨s, r, legal, late, resume, by simpa [y, pushed, x, t, task] using replay⟩

end Example
end Finality

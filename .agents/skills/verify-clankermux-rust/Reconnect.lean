import Frames
open Aeneas Aeneas.Std Result entry.stream entry.reconnect entry.proto.message
namespace Reconnect

theorem liveCursor {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) :
    ∃ cursor, entry.reconnect.Session.cursor ⟨⟨s⟩⟩ = ok cursor ∧
      cursor.offset.val = xs.length ∧ cursor.marker.val = ms.length := by
  obtain ⟨n, latest, count⟩ := latestSequence r
  unfold entry.reconnect.Session.cursor
  simp only [(byteCursors r).2.2, checkedMk fits, latest, bind_ok]
  exact ⟨_, rfl, UScalar.ofNatCore_val_eq fits, count⟩

theorem openGate {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (incarnation : String) (request : Open) :
    ∃ message, entry.reconnect.open ⟨incarnation⟩ request ⟨⟨s⟩⟩ = ok (
      match request.resume with
      | none => .Ok none
      | some a =>
        if a.incarnation ≠ incarnation then .Ok none
        else if a.marker.val ≤ ms.length then .Ok (some ⟨a.offset, a.marker⟩)
        else .Err (.InvalidRequest, message)) := by
  obtain ⟨cursor, get, _, count⟩ := liveCursor r fits
  refine ⟨"", ?_⟩
  unfold entry.reconnect.open
  cases request.resume with
  | none => simp [entry.core.option.Option.filter]
  | some a =>
    simp [entry.core.option.Option.filter,
      entry.reconnect.open.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResumeBool.call_once,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq]
    split
    · simp [entry.reconnect.open.closure_1.Insts.CoreOpsFunctionFnOnceTupleResumeStreamCursor.call_once,
        entry.reconnect.open.closure_2.Insts.CoreOpsFunctionFnOnceTupleStreamCursorBool.call_once,
        alloc.string.String.Insts.CoreConvertFromShared0Str.from, *]
      split <;> split <;> first | rfl | omega
    · simp [*]

private def request (resume : Option Resume) : Open := ⟨"s", false, none, none, resume⟩

theorem openWitness :
    ∃ s message, entry.stream.Stream.new (1#usize) (1#usize) = ok s ∧
      let gate := fun resume => entry.reconnect.open ⟨"now"⟩ (request resume) ⟨⟨s⟩⟩
      gate none = ok (.Ok none) ∧
      gate (some ⟨"old", 0#u64, 18446744073709551615#u64⟩) = ok (.Ok none) ∧
      gate (some ⟨"now", 1#u64, 0#u64⟩) = ok (.Ok (some ⟨1#u64, 0#u64⟩)) ∧
      gate (some ⟨"now", 0#u64, 1#u64⟩) = ok (.Err (.InvalidRequest, message)) := by
  obtain ⟨s, start⟩ := constructSuccess (1#usize) (1#usize)
  have run := fun resume => openGate (.start start) (by simp [UScalar.inBounds]) "now" (request resume)
  obtain ⟨_, absent⟩ := run none
  obtain ⟨_, old⟩ := run (some ⟨"old", 0#u64, 18446744073709551615#u64⟩)
  obtain ⟨_, same⟩ := run (some ⟨"now", 1#u64, 0#u64⟩)
  obtain ⟨msg, future⟩ := run (some ⟨"now", 0#u64, 1#u64⟩)
  exact ⟨s, msg, start, absent, old, same, future⟩

inductive Grows (s : entry.stream.Stream) (xs : List Std.U8) (ms : List Recorded) :
    entry.stream.Stream → List Std.U8 → List Recorded → Prop where
  | refl : Grows s xs ms s xs ms
  | add {t ys ns u k} : Grows s xs ms t ys ns → t.add_marker k = ok u →
      Grows s xs ms u ys (ns ++ [⟨ns.length + 1, ys.length, k⟩])
  | append {t ys ns u chunk} : Grows s xs ms t ys ns → t.append chunk = ok u →
      Grows s xs ms u (ys ++ chunk.val) ns

theorem growth {s c l xs ms b a t ys ns} (r : Reachable c l xs ms s)
    (ready : Ready c l xs ms b a) (g : Grows s xs ms t ys ns) :
    Reachable c l ys ns t ∧ Aligned ys ns b a := by
  induction g with
  | refl => exact ⟨r, ready.toAligned⟩
  | append _ h ih =>
    obtain ⟨prev, p⟩ := ih
    refine ⟨prev.append h, ?_, p.valid, p.seen, p.unseen⟩
    rw [List.length_append]
    exact p.hi.trans (Nat.le_add_right ..)
  | add _ h ih =>
    obtain ⟨prev, p⟩ := ih
    refine ⟨prev.add h, p.hi, ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact p.valid.trans (Nat.le_add_right ..)
    · rw [List.take_append_of_le_length p.valid]
      exact p.seen
    · rw [List.drop_append_of_le_length p.valid, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨p.unseen, p.hi⟩

theorem endReady {s c l xs ms} (r : Reachable c l xs ms s) :
    Ready c l xs ms xs.length ms.length := by
  refine ⟨⟨le_rfl, le_rfl, ?_, ?_⟩, Nat.sub_le .., max_le List.countP_le_length (Nat.sub_le ..)⟩
  · rw [List.take_length]
    exact (recordedOrder r).2
  · simp

theorem decisions {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (t : entry.Task)
    (valid : t.cursor.marker.val ≤ ms.length) :
    let stream := withSplit s cut
    let b := t.cursor.offset
    let a := t.cursor.marker
    let retained := xs.length - c.val ≤ b.val ∧ expired (xs.length - c.val) l.val ms ≤ a.val
    ∃ stop yes, stream.offset = ok stop ∧
      resume_session ⟨stream⟩ t.cursor = ok yes ∧
      (yes = true ↔ Complete stream xs ms b a stop) ∧
      (yes = true ↔ retained ∧ b.val ≤ xs.length) ∧
      Task.gap t ⟨stream⟩ = ok (if retained then Pull.Continue else Pull.Gap) := by
  obtain ⟨start, stop, keep, hs, ht, hk, lo, hi, mk, history⟩ :=
    replayComplete r fits cut t.cursor.offset t.cursor.marker valid
  let okBytes := xs.length - c.val ≤ t.cursor.offset.val
  refine ⟨stop, decide (okBytes ∧ t.cursor.offset.val ≤ xs.length ∧ keep = true), ht, ?_, ?_, ?_, ?_⟩
  · simp [resume_session, hs, ht, hk, lo, hi, okBytes]
    split_ifs <;> simp_all
  · simpa [lo, hi, okBytes] using history
  · simp only [decide_eq_true_eq, okBytes, mk]; tauto
  · simp [Task.gap, hs, hk, lo, ← mk]
    split_ifs <;> simp_all; omega

theorem afterWrites {s c l xs ms u ys ns} (r : Reachable c l xs ms s)
    (cut : Nat) (t : entry.Task) (ready : Ready c l xs ms t.cursor.offset.val t.cursor.marker.val)
    (writes : Grows s xs ms u ys ns) (fits : UScalar.inBounds .U64 ys.length) :
    let stream := withSplit u cut
    ∃ stop yes, Reachable c l ys ns u ∧ stream.offset = ok stop ∧
      resume_session ⟨stream⟩ t.cursor = ok yes ∧
      Task.gap t ⟨stream⟩ = ok (if yes then Pull.Continue else Pull.Gap) ∧
      (yes = true ↔ Complete stream ys ns t.cursor.offset t.cursor.marker stop) ∧
      (yes = true ↔ Ready c l ys ns t.cursor.offset.val t.cursor.marker.val) := by
  obtain ⟨next, aligned⟩ := growth r ready writes
  obtain ⟨stop, yes, endPos, resume, full, valid, gap⟩ :=
    decisions next fits cut t aligned.valid
  simp only [aligned.hi, and_true] at valid
  refine ⟨stop, yes, next, endPos, resume, ?_, full, valid.trans ?_⟩
  · simpa only [valid] using gap
  · exact ⟨fun ⟨lo, kept⟩ => ⟨aligned, lo, kept⟩,
      fun good => ⟨good.lo, good.kept⟩⟩

private def a := MarkerKind.Resized 80#u16 24#u16
private def b := MarkerKind.Resized 100#u16 30#u16
private def t : entry.Task := ⟨⟨0#u64,0#u64⟩, 1024#usize, 7#u32⟩

theorem tiedGap :
    ∃ s u v, entry.stream.Stream.new 1#usize 1#usize = ok s ∧
      s.add_marker a = ok u ∧ u.add_marker b = ok v ∧
      resume_session ⟨withSplit u 0⟩ t.cursor = ok true ∧
      Task.gap t ⟨withSplit u 0⟩ = ok Pull.Continue ∧
      resume_session ⟨withSplit v 0⟩ t.cursor = ok false ∧
      Task.gap t ⟨withSplit v 0⟩ = ok Pull.Gap := by
  obtain ⟨s, start⟩ := constructSuccess 1#usize 1#usize
  have r := Reachable.start start
  have fits : UScalar.inBounds .U64 ([] : List Std.U8).length := by simp [UScalar.inBounds]
  obtain ⟨u, one⟩ := markerSuccess r a fits (by simp [UScalar.inBounds])
    (by simp only [expired, earlier, List.countP_nil, List.length_nil]; scalar_tac)
  obtain ⟨v, two⟩ := markerSuccess (r.add one) b fits (by simp [UScalar.inBounds])
    (by simp [expired, earlier]; scalar_tac)
  have ready : Ready 1#usize 1#usize [] [] t.cursor.offset.val t.cursor.marker.val := endReady r
  have once := Grows.add (Grows.refl (s := s) (xs := []) (ms := [])) one
  obtain ⟨_, yes, _, _, pass, firstGap, _, retained⟩ := afterWrites r 0 t ready once fits
  obtain ⟨_, no, _, _, reject, lastGap, _, lost⟩ := afterWrites r 0 t ready (once.add two) fits
  have okFirst : yes = true := by
    apply retained.mpr
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [t, expired, earlier]
  have noSecond : no = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have kept := (lost.mp h).kept
    simp [t, expired, earlier] at kept
  subst yes no
  exact ⟨s, u, v, start, one, two, pass, firstGap, reject, lastGap⟩

end Reconnect

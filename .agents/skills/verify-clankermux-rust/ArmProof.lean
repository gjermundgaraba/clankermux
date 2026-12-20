import Validation
import StreamProof
import V2.WaitArm
import V2.WaitMark
open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)
namespace Wait

theorem liveCursor {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length)
    (session : plain.decision.Session) (live : Live) (body : session.body = .Live live)
    (stream : live.stream = s) :
    ∃ now, session.cursor = ok now ∧
      cursor now = (history xs ms).cursor := by
  obtain ⟨now, cut, pos, _⟩ := StreamProof.cut r fits
  refine ⟨now, ?_, pos⟩
  unfold plain.decision.Session.cursor
  rw [body]
  subst s
  exact cut

theorem parkedCursor {session : plain.decision.Session} {p : Parked}
    (body : session.body = .Parked p) :
    session.cursor = ok ⟨p.offset, p.marker⟩ := by
  simp [plain.decision.Session.cursor, body]

def requested (p : CursorParams) : V2.Cursor := ⟨p.offset.val, p.marker.val⟩

def agrees {T A : Type} (project : T → A)
    (actual : core.result.Result T (ErrorCode × String)) (expected : Except V2.ErrorCode A) : Prop :=
  match actual, expected with
  | .Ok x, .ok y => project x = y
  | .Err (.InvalidRequest, _), .error .invalidRequest => True
  | _, _ => False

theorem anchor {s : plain.decision.Session} {now : StreamCursor} (current : s.cursor = ok now)
    (after : Option CursorParams) :
    ∃ out, plain.decision.anchor s after = ok out ∧
      agrees cursor out (V2.Wait.anchor (cursor now) (after.map requested)) := by
  unfold plain.decision.anchor
  rw [current, bind_ok]
  cases after with
  | none => exact ⟨_, rfl, by simp [V2.Wait.anchor, agrees]⟩
  | some p =>
    simp only [V2.Wait.anchor, Option.map_some, Option.getD_some, requested, cursor]
    have step : (p.offset.val ≤ now.offset.val ∧ p.marker.val ≤ now.marker.val) ↔
        ¬p.offset > now.offset ∧ ¬p.marker > now.marker := by scalar_tac
    by_cases x : p.offset > now.offset
    · simp only [step, x, not_true_eq_false, false_and, ↓reduceIte]
      exact ⟨.Err (.InvalidRequest, ""), by simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format, entry.core.hint.must_use, bind_ok, core.fmt.rt.Argument, core.fmt.Arguments], by trivial⟩
    · by_cases y : p.marker > now.marker
      · simp only [step, x, y, not_true_eq_false, and_false, ↓reduceIte]
        exact ⟨.Err (.InvalidRequest, ""), by simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format, entry.core.hint.must_use, bind_ok, core.fmt.rt.Argument, core.fmt.Arguments], by trivial⟩
      · simp only [step, x, y, not_false_eq_true, and_self, ↓reduceIte]
        exact ⟨.Ok ⟨p.offset, p.marker⟩, rfl, rfl⟩

theorem livePosition {s c l xs ms} (r : Reachable c l xs ms s)
    (session : plain.decision.Session) (live : Live) (body : session.body = .Live live)
    (stream : live.stream = s) (offset : Std.U64) :
    ∃ pos, plain.decision.at session offset = ok pos ∧
      cursor pos = ⟨offset.val, V2.Wait.markerAt (history xs ms) c.val l.val offset.val⟩ := by
  obtain ⟨n, get, seq⟩ := seqAt r offset
  obtain ⟨_, latest, _, kept⟩ := StreamProof.storage r
  refine ⟨⟨offset, n⟩, by simp [plain.decision.at, body, stream, get], ?_⟩
  let h := history xs ms
  let floor := (h.minimumTail c.val l.val).marker
  have count : s.markers.items.length = h.markers.length - floor := by
    rw [← List.length_map (f := StreamProof.marker ∘ record), kept, List.length_drop]
  have bounds : floor ≤ h.markers.length := V2.Wait.floorBound h c.val l.val
  have lost : s.latest_seq.val - s.markers.items.length = floor := by
    change s.latest_seq.val = h.markers.length at latest
    omega
  simp only [cursor, V2.Wait.markerAt, seq, lost, ← kept, List.filter_map, List.length_map]
  rfl

theorem parkedPosition {session : plain.decision.Session} {p : Parked}
    (body : session.body = .Parked p) (offset : Std.U64) :
    plain.decision.at session offset = ok ⟨p.offset, p.marker⟩ := by
  simp [plain.decision.at, body, parkedCursor body]

def search (w : Waiter) : plain.Search := ⟨⟨w.facts.output⟩, w.scanned, w.plain⟩

def Initialized (w : Waiter) (f : Facts) (after : StreamCursor) (tick : Nat) : Prop :=
  w.facts = f ∧ w.after = after ∧ w.status_since.val = tick ∧ w.started = 0 ∧
  w.scanned = after.offset ∧ (search w).facts.output = f.output ∧
  Writer w.plain [] w.scanned ∧ view ⟨w.scanned, w.plain⟩ [] = V2.Wait.initial after.offset.val

theorem initWait (f : Facts) (after : StreamCursor) :
    ∃ w, Waiter.new f after = ok w ∧ Initialized w f after 0 := by
  obtain ⟨p, start, writer, empty⟩ := startSearch after.offset
  unfold Waiter.new
  simp only [start, tokio.time.instant.Instant.now, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, writer, empty⟩

theorem initSend (f : Facts) {s : plain.decision.Session} {now : StreamCursor}
    (current : s.cursor = ok now) :
    ∃ w, Waiter.for_send f s = ok w ∧ Initialized w f now s.records.tick.val := by
  obtain ⟨w, init, facts, after, _, started, scanned, output, writer, empty⟩ := initWait f now
  unfold Waiter.for_send
  simp only [Records.impl.tick, current, init, bind_ok]
  exact ⟨_, rfl, facts, after, rfl, started, scanned, output, writer, empty⟩

def instant (sample : Nat) (ns : tokio.time.instant.Instant) : Nat :=
  (sample + ns : Int).toNat

def shiftOrigin (w : Waiter) (elapsed : Nat) : Waiter :=
  { w with started := w.started - elapsed }

theorem shift (sample elapsed : Nat) (w : Waiter) :
    instant (sample + elapsed) (shiftOrigin w elapsed).started = instant sample w.started := by
  simp [shiftOrigin, instant]

def armedLike (compile : Compiler) (now : Nat) (w : Waiter) (v : V2.Wait.Arm) :=
  represents compile w.facts v.facts ∧ cursor w.after = v.after ∧
    w.status_since.val = v.statusSince ∧ instant now w.started = v.startedNs

theorem arm {compile f facts} (valid : represents compile f facts)
    (after : StreamCursor) (now : Nat) :
    ∃ w, Waiter.new f after = ok w ∧ Initialized w f after 0 ∧
      armedLike compile now w (V2.Wait.arm facts (cursor after) now) := by
  obtain ⟨w, call, start⟩ := initWait f after
  have ⟨kept, pos, tick, sampled, _⟩ := start
  exact ⟨w, call, start, by simp only [armedLike, V2.Wait.arm, kept, pos, tick, sampled, instant,
    valid, and_self, Int.add_zero, Int.toNat_natCast]⟩

theorem forSend {compile f facts} (valid : represents compile f facts)
    {s : plain.decision.Session} {pos : StreamCursor} (current : s.cursor = ok pos) (now : Nat) :
    ∃ w, Waiter.for_send f s = ok w ∧ Initialized w f pos s.records.tick.val ∧
      armedLike compile now w (V2.Wait.forSend facts (cursor pos) s.records.tick.val now) := by
  obtain ⟨w, call, start⟩ := initSend f current
  have ⟨kept, atPos, tick, sampled, _⟩ := start
  exact ⟨w, call, start, by simp only [armedLike, V2.Wait.forSend, kept, atPos, tick, sampled, instant,
    valid, and_self, Int.add_zero, Int.toNat_natCast]⟩

end Wait

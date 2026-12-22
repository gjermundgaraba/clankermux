import ResumedBatch
import HeldRun

open Aeneas Aeneas.Std Result client_step NativeReceive
open V2.Client (Replay Playable play exits attempts)
namespace NativeBatch

def Received (ch : Std.U32) (limit : Nat) (p : Decode) (source : entry.Trace) (f : Frame) : Prop :=
  f.header.channel = ch ∧ f.header.length.val = f.payload.val.length ∧
  f.payload.val.length ≤ limit ∧
  match source with
  | .Output _ offset left right =>
    f.header.frame_type = .Output ∧
    f.payload.val.map U8.bv = V2.offsetBytes offset.bv ++ (left.val ++ right.val).map U8.bv
  | .Json .Resized _ (.Resized r) =>
    f.header.frame_type = .Resized ∧ p.resized f.payload = .ok (r.seq,r.offset,r.cols,r.rows)
  | .Json .Exited _ (.Exited e) =>
    f.header.frame_type = .Exited ∧ p.exited f.payload = .ok (e.seq,e.offset,e.exit)
  | _ => False

theorem decoded {ch limit p source f e}
    (wire : BatchWire.Linked ch limit source e)
    (received : Received ch limit p source f) :
    tagged f ∧ event f p = some e := by
  obtain ⟨_, _, _, body⟩ := received
  cases source with
  | Output c off left right =>
    obtain ⟨tag, received⟩ := body
    obtain ⟨_, _, _, _, _, _, _, _, encoded, value, _⟩ := wire
    rw [encoded] at value
    exact ⟨.inl tag, by simpa only [event, tag, received, V2.offsetRoundTrip] using value⟩
  | Json kind c desc =>
    cases desc <;> cases kind <;> try contradiction
    all_goals
      obtain ⟨tag, read⟩ := body
      simp only [BatchWire.Linked, StreamProof.event] at wire
      split at wire <;> try contradiction
      simp [tagged, event, tag, read, Except.toOption, ← wire]

theorem roomFor {p f e} (body : event f p = some e) {history : V2.History} {limit start stop}
    (first : history.Delivers limit start [e] stop) (bytes : history.bytes.length ≤ Std.U64.max) :
    room f p := by
  rw [room, body]
  cases e with
  | marker => trivial
  | output off data =>
    have bound := first.aligned.1.trans bytes
    have step := first.tracked
    simp [V2.track] at step
    rw [← step.2.2.2] at bound
    exact bound

variable {H : Type} (h : Handler H) (d : core.default.Default H) (p : Decode)

def Resizes : Attachment H → Log H → List Frame → Prop
  | _, _, [] => True
  | s, seen, f :: fs =>
    (∀ t, s.state = .Streaming t → reply t f p = true) ∧
    ∀ next calls, s.dispatch_held h d f seen p = ok (.Ok (), next, calls) →
      Resizes next calls fs

inductive Dispatched : Attachment H → Log H → List Frame → Attachment H → Log H → Prop
  | nil {s seen} : Dispatched s seen [] s seen
  | cons {s seen f next calls fs final log}
      (ok : s.dispatch_held h d f seen p = ok (.Ok (), next, calls))
      (tail : Dispatched next calls fs final log) :
      Dispatched s seen (f :: fs) final log

private theorem consume {ch limit traces events frames}
    (wire : List.Forall₂ (BatchWire.Linked ch limit) traces events)
    (received : List.Forall₂ (Received ch limit p) traces frames)
    {history : V2.History} (bytes : history.bytes.length ≤ Std.U64.max)
    (markers : history.markers.length < Std.U64.max)
    {start s : Attachment H} {base seen : Log H} {m : Replay} {stop : V2.Cursor}
    (current : Reflects start s base seen m) (clean : m.failure = none)
    (ready : Playable m.ended (attempts events) events)
    (delivered : history.Delivers limit m.cursor events stop)
    (resize : Resizes h d p s seen frames) :
    ∃ final calls, Dispatched h d p s seen frames final calls ∧
      NativeReceive.Attempts h d p s seen frames (attempts events) ∧
      Reflects start final base calls (play m (attempts events)) ∧
      phase final.state = some (m.ended || events.any exits) := by
  induction wire generalizing frames s seen m with
  | nil =>
    cases received
    exact ⟨_, _, .nil, .empty, current, by simpa using current.active⟩
  | @cons source e traces events link _ ih =>
    cases received with
    | @cons _ f _ fs got rest =>
      obtain ⟨tag, body⟩ := decoded link got
      have live : m.ended = false := by
        cases eq : m.ended <;> first | rfl | rw [eq] at ready; cases ready
      rw [live] at ready
      have playable : Playable (exits e) (attempts events) events := by
        cases ready with | read tail => exact tail
      obtain ⟨mid, first, later⟩ := V2.History.Delivers.interrupt (a := [e]) (b := events) delivered
      have space := roomFor body first bytes
      have count := Nat.lt_of_le_of_lt first.origin.2.1 markers
      obtain ⟨r, next, called, run, reflect, result⟩ :=
        one h d start s base seen m f p current clean tag space count
      have value : item s f p = ⟨some e, true⟩ := by
        unfold item
        rw [body]
        cases state : s.state <;> try rfl
        simp only [resize.1 _ state]
      rw [value] at reflect result
      obtain ⟨pos, success⟩ := V2.Client.follows limit m.cursor mid e first.tracked
      let step := m.next ⟨some e, true⟩
      have applied : step.failure = none ∧ step.ended = exits e ∧ step.cursor = mid := by
        simp [step, Replay.next, clean, live, success, pos]
      cases result.1.mpr applied.1
      rw [← applied.2.1] at playable
      rw [← applied.2.2] at later
      obtain ⟨final, calls, dispatch, actual, observed, mode⟩ :=
        ih rest reflect applied.1 playable later (resize.2 next called run)
      rw [show (m.next ⟨some e, true⟩).ended = _ from applied.2.1] at mode
      refine ⟨final, calls, .cons run dispatch, ?_, observed, by simpa [live] using mode⟩
      change NativeReceive.Attempts _ _ _ _ _ _ (⟨some e, true⟩ :: attempts events)
      rw [← value]
      exact .pass run actual

def initial (s : Attachment H) : Replay := ⟨position s, false, operations s, [], none⟩

structure Applied (s : Attachment H) (base : Log H) (frames : List Frame)
    (events : List V2.StreamEvent) (stop : V2.Cursor) (final : Attachment H) (calls : Log H) : Prop where
  success : Dispatched h d p s base frames final calls
  actual : NativeReceive.Attempts h d p s base frames (attempts events)
  replay : Reflects s final base calls (play (initial s) (attempts events))
  cursor : position final = stop
  phase : NativeReceive.phase final.state = some (events.any exits)
  emitted : Sent base s.session events calls

theorem receive {stream t z history traces events}
    (sent : ResumedBatch.Sent stream t z history traces events)
    (bytes : history.bytes.length ≤ Std.U64.max)
    (markers : history.markers.length < Std.U64.max)
    (s : Attachment H) (base : Log H) {terminal} (active : s.state = .Streaming terminal)
    (pos : position s = StreamProof.cursor t.cursor)
    (frames : List Frame)
    (received : List.Forall₂ (Received t.channel t.max_frame.val p) traces.val frames)
    (resize : Resizes h d p s base frames) :
    ∃ final calls, Applied h d p s base frames events (StreamProof.cursor z.cursor) final calls := by
  have start : Reflects s s base base (initial s) :=
    ⟨rfl, by rw [active]; rfl, rfl, rfl, rfl, .start⟩
  have delivery := sent.serves.toDelivers
  rw [← pos] at delivery
  obtain ⟨final, calls, dispatch, actual, reflect, phase⟩ :=
    consume h d p sent.wire received bytes markers start rfl sent.ready delivery resize
  obtain ⟨_, stop, fired⟩ := V2.Client.progress (initial s) _ _ _ _ sent.ready rfl delivery.tracked
  refine ⟨final, calls, dispatch, actual, reflect, reflect.now.trans stop, phase, ?_⟩
  have observed := reflect.events
  rw [fired] at observed
  exact observed

end NativeBatch

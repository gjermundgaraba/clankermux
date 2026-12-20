import StreamProof
import WriterModel.Funs
import V2.Writer

open Aeneas Aeneas.Std Result
open V2.Writer
namespace WriterProof

abbrev Frame := alloc.vec.Vec Std.U8
abbrev Outcome := core.result.Result Unit Unit

def bytes (f : Frame) := f.val.map StreamProof.byte
def item (x : writer.Outgoing) : Item := ⟨bytes x.frame, x.last⟩
def blank : writer.Offer := ⟨none, none, none, false⟩

theorem wireBytes (f : Frame) :
    (bytes f).map UInt8.toBitVec = f.val.map (fun x => x.bv) := by
  rw [bytes, List.map_map]
  rfl

theorem initial (l : writer.proto.limits.Limits) :
    ∃ w closing, writer.init l = ok (w, closing) ∧
      w.max_frame.val = min l.max_frame.val Std.Usize.max ∧
      w.queued.val = Queue.initial.queued ∧ closing = Queue.initial.closing := by
  obtain ⟨m, h, hm⟩ := markerCap l.max_frame
  change writer.proto.limits.cap l.max_frame = ok m at h
  exact ⟨⟨m, 0#usize⟩, false, by simp [writer.init, h], hm, rfl, rfl⟩

def observed (before : Nat) (closing accepted : Bool) (t : writer.Offer) : Offer :=
  ⟨t.attempt.map item, accepted, before + (t.debit.map UScalar.val).getD 0,
   t.close.getD closing, t.notify⟩

theorem watermark : writer.HIGH_WATER = ok (262144#usize) := by
  unfold writer.HIGH_WATER
  exact checkedMk (ty := .Usize) (n := 262144) (by scalar_tac)

theorem pause (w : writer.Writer) :
    w.over_high_water = ok (paused w.queued.val) := by
  simp [writer.Writer.over_high_water, watermark, paused, highWater]
  rfl

theorem recheck (w : writer.Writer) :
    w.recheck false = ok (paused w.queued.val) := by
  simp [writer.Writer.recheck, pause]
  cases paused w.queued.val <;> rfl

theorem closed (w : writer.Writer) (closing tx : Bool) :
    w.is_closed closing tx = ok (V2.Writer.closed closing tx) := by
  cases closing <;> rfl

theorem offer (w : writer.Writer) (f : Frame) (closing : Bool) (rx : Outcome)
    (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    ∃ accepted t, w.send f closing rx blank = ok (accepted, t) ∧
      observed w.queued.val closing accepted t =
        send w.max_frame.val w.queued.val closing (core.result.Result.ok? rx) (bytes f) ∧
      t.debit = (if closing then none else some f.len) ∧
      t.close = (if t.notify then some true else none) ∧
      t.attempt = (if closing then none else some ⟨f, false⟩) := by
  cases closing
  · obtain ⟨n, add, nval⟩ := checkedSum w.queued f.len (by scalar_tac) rfl
    unfold highWater at limit
    have bound : UScalar.inBounds .Usize (4 * w.max_frame.val) := by scalar_tac
    have mul : 4#usize * w.max_frame = ok (UScalar.ofNatCore (ty := .Usize) _ bound) :=
      checkedMk bound
    obtain ⟨m, plus, mval⟩ := checkedSum (262144#usize)
      (UScalar.ofNatCore _ bound) (by scalar_tac) rfl
    cases rx <;> simp [writer.Writer.send, add, mul, watermark, plus, nval, mval,
      core.result.Result.is_ok, core.result.Result.ok?, send, overLimit, highWater,
      observed, blank, bytes, item] <;> split <;> simp_all
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem last (w : writer.Writer) (f : Frame) (closing : Bool) (rx : Outcome) :
    ∃ t, w.send_last f closing rx blank = ok t ∧ t.debit = none ∧ t.close = some true ∧
      observed w.queued.val closing (t.attempt.isSome && core.result.Result.ok? rx) t =
        sendLast w.queued.val closing (core.result.Result.ok? rx) (bytes f) := by
  cases closing <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

def blankDrain : writer.Drain := ⟨none, none, false, false, false⟩

def effects (before : Nat) (f : Option Frame) (t : writer.Drain) (d : Drain) : Prop :=
  t.frame = f ∧
  before - (t.credit.map UScalar.val).getD 0 = d.queued ∧ t.wake = d.wake ∧
  t.credit = (if d.progress = .more then f.map alloc.vec.Vec.len else none) ∧
  t.more = decide (d.progress = .more) ∧ t.finish = decide (d.progress = .finish)

theorem exhausted (before : Std.Usize) (result : Outcome) :
    ∃ t, writer.write_queued before none result blankDrain = ok t ∧
      effects before.val none t (V2.Writer.exhausted before.val) := by
  simp [writer.write_queued, effects, blankDrain, V2.Writer.exhausted]

theorem write (before : Std.Usize) (x : writer.Outgoing) (result : Outcome)
    (room : x.frame.val.length ≤ before.val ∨ x.last = true) :
    ∃ t, writer.write_queued before (some x) result blankDrain = ok t ∧
      effects before.val (some x.frame) t (drain before.val (item x) (core.result.Result.ok? result)) := by
  cases result with
  | Err => simp [writer.write_queued, core.result.Result.is_err, effects,
      blankDrain, drain, core.result.Result.ok?]
  | Ok =>
    cases h : x.last
    · obtain ⟨n, diff, val⟩ := checkedDiff before x.frame.len (by simp_all)
      simp [writer.write_queued, core.result.Result.is_err, diff, h, watermark,
        core.result.Result.ok?, effects, drain, blankDrain, item, bytes, paused, highWater, val]
      split <;> simp_all; omega
    · simp [writer.write_queued, core.result.Result.is_err, h, effects,
        blankDrain, drain, V2.Writer.exhausted, item, core.result.Result.ok?]

theorem shutdown (selected : Bool) (join : Outcome) :
    writer.disconnect selected join ⟨false, false⟩ = ok (match
      disconnect selected (core.result.Result.ok? join) with
      | .abort => ⟨false, true⟩
      | .flush => ⟨true, false⟩
      | .flushThenAbort => ⟨true, true⟩) := by
  cases selected <;> cases join <;>
    simp [writer.disconnect, disconnect, core.result.Result.is_ok, core.result.Result.ok?]

theorem service {m : Nat} {q : Queue} {xs : List Item} (before : Std.Usize)
    (x : writer.Outgoing) (result : Outcome) (r : Run m q) (live : q.progress = .more)
    (n : before.val = q.queued) (head : q.pending = item x :: xs) :
    ∃ t, writer.write_queued before (some x) result blankDrain = ok t ∧
      effects before.val (some x.frame) t (drain before.val (item x) (core.result.Result.ok? result)) ∧
      Run m (q.write (item x) (core.result.Result.ok? result)) := by
  have room := r.canWrite head
  simp only [item, bytes, List.length_map, ← n] at room
  obtain ⟨t, h, out⟩ := write before x result room
  exact ⟨t, h, out, r.write live head _⟩

theorem transfer (f : Frame) (result : Outcome) :
    ∃ t x charged d,
      writer.Writer.send ⟨1024#usize, 0#usize⟩ f false (.Ok ()) blank = ok (true, t) ∧
      t.attempt = some x ∧ t.debit = some charged ∧
      writer.write_queued charged (some x) result blankDrain = ok d ∧
      d.frame = some f ∧ d.finish = false ∧ d.more = core.result.Result.ok? result ∧
      d.credit = (if core.result.Result.ok? result then some charged else none) := by
  obtain ⟨a, t, h, eq, debit, _, attempt⟩ :=
    offer ⟨1024#usize, 0#usize⟩ f false (.Ok ()) (by scalar_tac) (by unfold highWater; scalar_tac)
  have accepted : a = true := congrArg Offer.accepted eq
  subst a
  obtain ⟨d, sent, out⟩ := write f.len ⟨f, false⟩ result (by simp)
  refine ⟨t, ⟨f, false⟩, f.len, d, h, attempt, debit, sent, ?_⟩
  cases result <;> simp [effects, drain, item, core.result.Result.ok?] at out ⊢ <;> tauto

end WriterProof

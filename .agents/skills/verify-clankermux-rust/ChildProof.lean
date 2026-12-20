import Child.Funs
import StreamSourceProof
import PagesExample
import Signals
import V2.ChildClock

open Aeneas Aeneas.Std Result V2.ChildClock V2.OutputLog child

namespace ChildProof

abbrev Wall := jiff.timestamp.Timestamp

theorem display (t : Wall) : now t = t.display t.instant := rfl

theorem spawn (pid : Std.U32) (t : Wall) :
    child.start (some pid) t = (do
      let stamp ← t.display t.instant
      ok ⟨⟨some pid, pid⟩, stamp, none, none⟩) := by
  simp [child.start, tokio.process.Child.id, core.option.Option.expect, display, ofOption]

theorem missing (t : Wall) : child.start none t = fail .panic := by
  simp [child.start, tokio.process.Child.id, core.option.Option.expect, ofOption]

theorem leader (pid : Std.U32) (valid : V2.Signals.validPid pid.val = true) :
    ∃ p : Std.I32, child.leader (some pid) = ok p ∧ p.val = pid.val := by
  let p : Std.I32 := ⟨pid.bv⟩
  have small : 2 * pid.bv.toNat < 2^32 := by
    change 2 * pid.val < 2^32
    simp [V2.Signals.validPid] at valid
    omega
  have same : p.val = pid.val := BitVec.toInt_eq_toNat_of_lt small
  have pos : 0 < p.val := by
    simp [V2.Signals.validPid] at valid
    omega
  refine ⟨p, ?_, same⟩
  have cast : core.num.U32.cast_signed pid = ok p := rfl
  simp [child.leader, tokio.process.Child.id, core.option.Option.unwrap, ofOption, cast,
    rustix.pid.Pid.from_raw, signals.rustix.pid.Pid.from_raw, not_lt.mpr pos.le, pos.ne']

theorem rejected : child.leader none = fail .panic ∧ child.leader (some 0#u32) = fail .panic := by
  have zero : core.num.U32.cast_signed 0#u32 = ok 0#i32 := rfl
  simp [child.leader, tokio.process.Child.id, core.option.Option.unwrap, ofOption,
    zero, rustix.pid.Pid.from_raw, signals.rustix.pid.Pid.from_raw]

theorem cleared (l : Live) : clear l = ok ⟨none, l.pgid⟩ := rfl

theorem finished (s : Session) (e : proto.message.Exit) (t : Wall) :
    s.finish e t = (do
      let stamp ← t.display t.instant
      ok { s with exited_at := some stamp, exit := some e }) := by
  cases e <;> simp [Session.finish, display, proto.message.Exit.Insts.CoreCloneClone.clone,
    alloc.string.String.Insts.CoreCloneClone.clone]

def fromWait : drain.proto.message.Exit → proto.message.Exit
  | .Code n => .Code n
  | .Signal s => .Signal s

def handed : signals.proto.message.Exit → drain.env.Status
  | .Code n => .Code n
  | .Signal s => .Signal s

def childResult (r : signals.os.Reap) (e : signals.proto.message.Exit) : drain.env.Child :=
  ⟨handed e, match r with
  | .Err _ => none
  | .Ok _ => some (handed e)⟩

def asPage : proto.message.Exit → entry.proto.message.Exit
  | .Code n => .Code n
  | .Signal s => .Signal s

def page (s : Session) (base : entry.pages.Session) (live : entry.pages.Live) :=
  { base with
    body := .Live { live with pid := s.live.pid }
    created_at := s.created_at
    exited_at := s.exited_at
    exit := s.exit.map asPage }

def Reads (s : Session) (expected : Fields) : Prop :=
  ∀ (base : entry.pages.Session) (live : entry.pages.Live) (inspect : Bool),
    Pages.Valid { base with body := .Live live } →
    ∃ t, (page s base live).to_proto inspect = ok t ∧ observe (Pages.project t) = expected

theorem reader (s : Session) :
    Reads s ⟨s.live.pid.map UScalar.val, V2.Status.ofObservation true s.exited_at,
      s.created_at, s.exited_at, (s.exit.map asPage).map StreamProof.exit⟩ := by
  intro base live inspect h
  have valid : Pages.Valid (page s base live) := by
    refine ⟨h.titleLen, h.pathLen, ?_, h.offset⟩
    intro l eq
    cases eq
    exact h.ring live rfl
  obtain ⟨t, run, eq⟩ := Pages.session _ valid inspect
  refine ⟨t, run, ?_⟩
  rw [eq]
  cases inspect <;> rfl

open OutputLog drain in
theorem waited (r : signals.os.Reap) (handle : Std.U64) (ps : List Poll)
    (dir : Option marker.env.Path) (id : Str) (flushed : Bool)
    (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (some handle.val) false flushed (V2.OutputLog.start dir.isSome) ps = some e) :
    let status := V2.Signals.result .linux (SignalProof.encodeReap r)
    ∃ code c trace calls,
      signals.resolve SignalProof.converter r () = ok code ∧
      Output.wait (screen (some handle)) ⟨ps, flushed, false, []⟩ empty
        (childResult r code) (present dir.isSome) none = ok (c, trace, joined empty (some handle)) ∧
      trace.events = e.effects ∧ value c = completion e status ∧
      drain.created ⟨(), handle, ()⟩ ⟨ps, flushed, false, []⟩ empty (childResult r code)
        (present dir.isSome) ⟨dir, []⟩ id = ok (trace, joined empty (some handle), calls) ∧
      (calls.calls.map call).getLast? = some (.ended handle.val status) ∧
      StreamProof.exit (asPage (fromWait c.exit)) = status := by
  intro status
  obtain ⟨code, cvt, eq⟩ := SignalProof.reap r
  have projected : Follow.status (reaped (childResult r code) false) = status := by
    cases r with
    | Err => rfl
    | Ok pair => cases code <;> exact eq
  obtain ⟨c, t, calls, done, correct, events, sent, view⟩ :=
    OutputLog.created dir id handle ps flushed (childResult r code) e room run
  rw [projected] at correct view
  refine ⟨code, c, t, calls, cvt, done, events, correct, sent, ?_, ?_⟩
  · rw [view]
    cases dir <;> cases bad : e.incomplete <;> simp [V2.OutputLog.created, bad]
  have same : Follow.status (env.handoff c.exit) = status :=
    congrArg V2.Log.Completion.exit correct
  cases h : c.exit <;> rw [h] at same <;> exact same

open OutputLog drain in
theorem history (pid : Std.U32) (birth death : Wall) (created ended : String)
    (first : birth.display birth.instant = ok created)
    (last : death.display death.instant = ok ended)
    (r : signals.os.Reap) (handle : Std.U64) (ps : List Poll)
    (dir : Option marker.env.Path) (id : Str) (flushed : Bool)
    (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (some handle.val) false flushed (V2.OutputLog.start dir.isSome) ps = some e) :
    let status := V2.Signals.result .linux (SignalProof.encodeReap r)
    ∃ initial live code c trace calls final,
      child.start (some pid) birth = ok initial ∧
      Reads initial (fields created (.alive pid.val)) ∧
      signals.resolve SignalProof.converter r () = ok code ∧
      Output.wait (screen (some handle)) ⟨ps, flushed, false, []⟩ empty
        (childResult r code) (present dir.isSome) none = ok (c, trace, joined empty (some handle)) ∧
      trace.events = e.effects ∧ value c = completion e status ∧
      drain.created ⟨(), handle, ()⟩ ⟨ps, flushed, false, []⟩ empty (childResult r code)
        (present dir.isSome) ⟨dir, []⟩ id = ok (trace, joined empty (some handle), calls) ∧
      (calls.calls.map call).getLast? = some (.ended handle.val status) ∧
      clear initial.live = ok live ∧
      Reads { initial with live } (fields created .draining) ∧
      Session.finish { initial with live } (fromWait c.exit) death = ok final ∧
      Reads final (fields created (.ended ended status)) ∧
      (Known .linux (SignalProof.encodeReap r) →
        reports (listed .linux) (SignalProof.encodeReap r) (StreamProof.exit (asPage (fromWait c.exit)))) := by
  intro status
  obtain ⟨code, c, trace, calls, cvt, done, events, correct, sent, view, same⟩ :=
    waited r handle ps dir id flushed e room run
  let initial : Session := ⟨⟨some pid, pid⟩, created, none, none⟩
  let live : Live := ⟨none, pid⟩
  let final : Session := ⟨live, created, some ended, some (fromWait c.exit)⟩
  refine ⟨initial, live, code, c, trace, calls, final, ?_, reader initial, cvt, done, events, correct, sent, view,
    cleared _, reader { initial with live }, ?_, ?_, ?_⟩
  · simp [spawn, first, initial]
  · simp [finished, last, final, initial]
  · unfold status
    rw [← same]
    exact reader final
  · rw [same]
    exact accurate _ _

namespace Example

def body (s : entry.stream.Stream) : entry.pages.Live :=
  ⟨none, ⟨80#u16, 24#u16, "job", "/"⟩, s⟩

private theorem valid {s cap count xs ms} (reach : Reachable cap count xs ms s)
    (bound : xs.length ≤ Std.U64.max) :
    Pages.Valid { Pages.Example.parked "a" with body := .Live (body s) } := by
  constructor
  · change 3 ≤ Std.U32.max; scalar_tac
  · change 1 ≤ Std.U32.max; scalar_tac
  · intro l h
    cases h
    have ⟨_, _, bytes⟩ := historyBytes reach
    change s.ring.items.length ≤ _
    rw [bytes, List.length_drop]
    scalar_tac
  · change (Pages.coords (.Live (body s))).offset ≤ _
    rw [Pages.history (l := body s) reach]
    exact bound

def wall : Wall :=
  ⟨0, fun _ => ok (render ⟨1970, 1, 1, 0, 0, 0⟩ 0)⟩

def late : List Poll := [⟨none, .data 65 [] (by decide), true⟩, ⟨none, .eof, true⟩]

open OutputLog drain in
theorem inspect (limits : entry.proto.limits.Limits) :
    let base := Pages.Example.parked "a"
    let r : signals.os.Reap := .Ok (some 15#i32, none)
    let stamp := "1970-01-01T00:00:00Z"
    ∃ initial live code c trace final a b d origin after cap count xs ms,
      child.start (some 39#u32) wall = ok initial ∧
      signals.resolve SignalProof.converter r () = ok code ∧
      Output.wait (screen (some 5#u64)) ⟨late, true, false, []⟩ empty
        (childResult r code) none none = ok (c, trace, joined empty (some 5#u64)) ∧
      (value c).offset = 1 ∧
      clear initial.live = ok live ∧
      Session.finish { initial with live } (fromWait c.exit) wall = ok final ∧
      entry.source.create limits = ok (StreamSourceProof.session origin none) ∧
      (page initial base (body origin)).to_proto true = ok a ∧
      (page { initial with live } base (body origin)).to_proto true = ok b ∧
      Reachable cap count xs ms after ∧
      StreamProof.history xs ms = ⟨[65], [⟨1, 1, .exited (.signal "TERM")⟩]⟩ ∧
      (page final base (body after)).to_proto true = ok d ∧
      observe (Pages.project a) = ⟨some 39, .running, stamp, none, none⟩ ∧
      observe (Pages.project b) = ⟨none, .running, stamp, none, none⟩ ∧
      observe (Pages.project d) = ⟨none, .exited, stamp, some stamp, some (.signal "TERM")⟩ ∧
      reports (listed .linux) (SignalProof.encodeReap r) (StreamProof.exit (asPage (fromWait c.exit))) := by
  intro base r stamp
  let e : End := ⟨[65], [.output 5 [65], .emit], true⟩
  obtain ⟨initial, live, code, c, trace, _, final, created, first, cvt, done, _, result, _, _, clear,
    middle, finished, last, reported⟩ :=
    history 39#u32 wall wall stamp stamp rfl rfl r 5#u64 late none (toStr "a") true e
      (by change 1 ≤ Std.U64.max; scalar_tac) (by rfl)
  obtain ⟨origin, _, _, _, after, cap, count, xs, ms, init, _, _, _, _, _, reach, written⟩ :=
    StreamSourceProof.driven (limits := limits) (managed := false) (flushed := true)
      (polls := late) (read := e) stamp (childResult r code) none (toStr "a") 5#u64
      (by simp) (by rfl) (by change 1 ≤ _; scalar_tac) (by change 1 < _; scalar_tac)
  have term : StreamProof.exit (Follow.toStream (reaped (childResult r code) false)) =
      .signal "TERM" := by
    obtain ⟨_, also, eq⟩ := SignalProof.reap r
    rw [cvt] at also
    cases ok_injective also
    cases code <;> exact eq
  rw [term] at written
  have one : xs.length = 1 := by
    simpa [StreamProof.history, e] using congrArg (fun h => h.bytes.length) written
  obtain ⟨_, _, initialStream, also, _, _, empty, _⟩ := StreamSourceProof.create limits
  have equal := ok_injective (init.symm.trans also)
  have initialEq : origin = initialStream := by
    simpa [StreamSourceProof.session] using equal
  subst initialStream
  have before := valid empty (by simp)
  have afterFit := valid reach (by rw [one]; scalar_tac)
  obtain ⟨a, showA, va⟩ := first base _ true before
  obtain ⟨b, showB, vb⟩ := middle base _ true before
  obtain ⟨d, showD, vd⟩ := last base _ true afterFit
  exact ⟨initial, live, code, c, trace, final, a, b, d, origin, after, cap, count, xs, ms,
    created, cvt, done, by rw [result]; rfl, clear, finished, init, showA, showB, reach,
    written, showD, va, vb, vd, reported (.signal 15 "TERM" (by unfold listed; decide +kernel))⟩

end Example
end ChildProof

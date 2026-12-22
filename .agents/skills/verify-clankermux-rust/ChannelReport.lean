import ChannelInput
import ActiveSize

open Aeneas Aeneas.Std Result

open entry.size

namespace Submission

def find (xs : List Attachment) (id : Std.U64) :=
  xs.findM? (fun a => selected a id)

theorem locate (xs : List Attachment) (id : Std.U64)
    (unique : (xs.map (fun a => a.id.val)).Nodup) :
    ∃ left found right,
      find xs id = ok found ∧
      xs = left ++ found.toList ++ right ∧
      (∀ v ∈ found, v.id = id) ∧
      id.val ∉ (left ++ right).map (fun a => a.id.val) := by
  induction xs with
  | nil => exact ⟨[], none, [], rfl, rfl, by simp, by simp⟩
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    have pick : find (a :: xs) id = if a.id = id then ok (some a) else find xs id := by
      unfold find
      rw [List.findM?, selected]
      by_cases h : a.id = id <;> simp [h]; rfl
    rw [pick]
    by_cases h : a.id = id
    · refine ⟨[], some a, xs, ?_, rfl, by simpa using h, ?_⟩
      · simp [h]
      · simpa [h] using unique.1
    · obtain ⟨left, found, right, got, split, same, outside⟩ := ih unique.2
      have ne : id.val ≠ a.id.val := fun eq => h (UScalar.eq_of_val_eq eq.symm)
      exact ⟨a :: left, found, right, by simp [h, got], by rw [split]; rfl, same,
        by rw [List.cons_append, List.map_cons, List.mem_cons]; exact not_or.mpr ⟨ne, outside⟩⟩

def clean (s : Session) := (s.attached.val.map (fun a => a.id.val)).Nodup

open ActiveSize
open Sizing (viewer report before proposed dimensions pending)

def window (s : Session) (l : Live) : V2.Size.Window :=
  ⟨before s, l.pending.map pending, l.timer_running⟩

private theorem livePlan {s : Session} {l : Live} (body : s.body = .Live l)
    (id : Std.U64) (v : entry.proto.message.Viewport) :
    (window s l).plan (writers s.attached.val) id.val (v.intent.map Sizing.intent) = plan s id v.intent := by
  simp [plan, body, window, V2.Size.Window.plan, before, Sizing.state, pending, Function.comp_def]

def applied (s : Session) (id : Std.U64) (v : entry.proto.message.Viewport) : Prop :=
    let now := Sizing.before s
    let report := Sizing.report v
    ∃ found left right updated next schedule,
      find s.attached.val id = ok found ∧
      now.viewers = left ++ (found.map Sizing.viewer).toList ++ right ∧
      entry.size.submit s found id v false = ok (false, next, updated, schedule) ∧
      updated = found.map (fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}) ∧
      (now.record id.val report.dimensions).viewers =
        left ++ (updated.map Sizing.viewer).toList ++ right ∧
      match s.body with
      | .Parked _ => next = s ∧ schedule = false
      | .Live l =>
        ∃ p, next = {s with body := .Live ⟨some p, true⟩} ∧
          (window s l).receive (writers s.attached.val) id.val (v.intent.map Sizing.intent)
            report s.exited_at.isNone s.trace.resized =
            (⟨now.record id.val report.dimensions, some (pending p), true⟩, schedule, false)

theorem submit (s : Session) (unique : clean s) (id : Std.U64) (v : entry.proto.message.Viewport)
    (delay : ActiveSize.plan s id v.intent = .delay) : applied s id v := by
  unfold applied
  intro now report
  obtain ⟨pre, found, post, got, split, source, others⟩ := locate _ id unique
  let left := pre.map Sizing.viewer
  let right := post.map Sizing.viewer
  have exactRows : now.viewers = left ++ (found.map Sizing.viewer).toList ++ right := by
    simp [now, left, right, Sizing.before, Sizing.state, split, Option.toList_map]
  have solo : id.val ∉ (left ++ right).map V2.Size.Viewer.id := by
    simpa [left, right, Sizing.viewer, Function.comp_def] using others
  refine ⟨found, left, right, ?_⟩
  cases body : s.body with
  | Live l =>
    obtain ⟨dirty, updated, p, stored, queued, merged⟩ := Sizing.submitted now l id found v left right
      exactRows source solo
    refine ⟨updated, {s with body := .Live ⟨some p, true⟩}, !l.timer_running, got, exactRows, ?_, ?_, ?_, p, rfl, ?_⟩
    · simp [entry.size.submit, ActiveSize.reportAction, delay, ActiveSize.action, stored, Session.live_mut, body, queued]
    · rw [Sizing.recordViewport, ok.injEq] at stored
      exact (Prod.mk.inj stored).2.symm
    · exact congrArg (fun w => w.state.viewers) merged
    · have pending := congrArg V2.Size.Window.pending merged
      simp only [V2.Size.Window.receive, livePlan body id v, delay]
      exact Prod.ext (congrArg (fun x => V2.Size.Window.mk (now.record id.val report.dimensions) x true)
        pending) rfl
  | Parked _ =>
    let updated := found.map fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}
    refine ⟨updated, s, false, got, exactRows, ?_, rfl, ?_, rfl, rfl⟩
    · simp [entry.size.submit, ActiveSize.reportAction, delay, ActiveSize.action, Sizing.recordViewport, Session.live_mut, body, updated]
    · exact (Sizing.recorded now id v.size found left right exactRows source solo).1

def ignored (s : Session) (id : Std.U64) (v : entry.proto.message.Viewport) : Prop :=
  (∀ found arm, entry.size.submit s found id v arm = ok (false, s, found, arm)) ∧
    ∀ l, s.body = .Live l →
      (window s l).receive (writers s.attached.val) id.val (v.intent.map Sizing.intent)
        (report v) s.exited_at.isNone s.trace.resized = (window s l, false, false)

def claimed (s : Session) (id : Std.U64) (v : entry.proto.message.Viewport) : Prop :=
  let now := before s
  let r := report v
  let recorded := now.record id.val r.dimensions
  ∃ found left right updated,
    find s.attached.val id = ok found ∧
    now.viewers = left ++ (found.map viewer).toList ++ right ∧
    recorded.viewers = left ++ (updated.map viewer).toList ++ right ∧
    updated = found.map (fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}) ∧
    match s.body with
    | .Parked _ => entry.size.submit s found id v false = ok (decide (recorded.viewers ≠ now.viewers), s, updated, false)
    | .Live l =>
      let (next, arm, send) := (window s l).receive (writers s.attached.val) id.val (v.intent.map Sizing.intent)
        r s.exited_at.isNone s.trace.resized
      s.trace.target = none → ∃ out,
        entry.size.submit s found id v false = ok (send, out, updated, arm) ∧
        out.body = .Live ⟨none, l.timer_running⟩ ∧
        next = ⟨{proposed out with viewers := recorded.viewers}, none, l.timer_running⟩ ∧
        if s.exited_at.isNone then
          out.trace.target = some v.size ∧ out.trace.profile = v.profile.or s.trace.profile ∧
          next.state.owner = some id.val
        else out = {s with body := .Live ⟨none, l.timer_running⟩}

private theorem latest (s : Session) (id : Std.U64) (i : Option entry.proto.message.ViewportIntent)
    (now : plan s id i = .immediate) :
    (before s).policy = .latest ∧ id.val ∈ (before s).viewers.map V2.Size.Viewer.id := by
  have good : Sizing.policy s.size_policy = .latest ∧ id.val ∈ writers s.attached.val := by
    rcases i with _ | _ | _ <;> simp [plan, V2.Size.decideReport] at now <;> split_ifs at now <;> simp_all
  refine ⟨good.1, ?_⟩
  obtain ⟨a, mem, eq⟩ := List.mem_map.mp good.2
  exact List.mem_map.mpr ⟨viewer a, List.mem_map.mpr ⟨a, (List.mem_filter.mp mem).1, rfl⟩, eq⟩

theorem claim (s : Session) (unique : clean s) (id : Std.U64) (v : entry.proto.message.Viewport)
    (apply : plan s id v.intent = .immediate) : claimed s id v := by
  obtain ⟨pol, has⟩ := latest s id v.intent apply
  obtain ⟨pre, found, post, got, split, source, others⟩ := locate _ id unique
  let left := pre.map viewer
  let right := post.map viewer
  have rows : (before s).viewers = left ++ (found.map viewer).toList ++ right := by
    simp [left, right, before, Sizing.state, split, Option.toList_map]
  have solo : id.val ∉ (left ++ right).map V2.Size.Viewer.id := by
    simpa [left, right, viewer, Function.comp_def] using others
  obtain ⟨recording, store⟩ := Sizing.recorded (before s) id v.size found left right rows source solo
  refine ⟨found, left, right, _, got, rows, recording, rfl, ?_⟩
  have issue {out changed} (run : s.apply_report v (.Attachment id) = ok (changed, out)) :
      entry.size.submit s found id v false = ok
        (changed || decide (((before s).record id.val (dimensions v.size)).viewers ≠ (before s).viewers),
          out, found.map (fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}), false) := by
    simp only [entry.size.submit, reportAction, apply, action, store, run, bind_ok]
    cases changed <;> simp; split <;> simp_all
  cases b : s.body with
  | Parked p => simpa only [Bool.false_or, report] using! issue (Sizing.parked s p v _ b)
  | Live l =>
    have keep : ((before s).record id.val (dimensions v.size)).viewers.map V2.Size.Viewer.id =
        (before s).viewers.map V2.Size.Viewer.id := by
      simp only [V2.Size.State.record, List.map_map]
      apply List.map_congr_left
      intro a _
      simp [apply_ite V2.Size.Viewer.id]
    let recd := (before s).record id.val (dimensions v.size)
    have recPolicy : recd.policy = .latest := pol
    have chosenRow : recd.select (.viewer id.val) (dimensions v.size) =
        {recd with current := dimensions v.size, owner := some id.val} := by
      change recd.viewers.map V2.Size.Viewer.id = _ at keep
      simp only [V2.Size.State.select, recPolicy, keep, has, ite_true]
    dsimp only [recd] at chosenRow recPolicy
    have prior : (l.pending.map pending).any V2.Size.Pending.recorded = l.pending.any Pending.recorded := by
      cases l.pending <;> rfl
    simp only [V2.Size.Window.receive, livePlan b id v, apply]
    simp only [window, V2.Size.Window.claim, prior]
    intro fresh
    cases ended : s.exited_at with
    | some stamp =>
      have stopped := Sizing.exited s l v (.Attachment id) b (by simp [ended])
      refine ⟨{s with body := .Live {l with pending := none}}, ?_, rfl, ?_, ?_⟩
      · simp only [Option.isNone_some, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, issue stopped, report, Bool.or_comm]; rfl
      · simp [proposed, before, Sizing.state, fresh, V2.Size.State.record]
      · simp [ended]
    | none =>
      obtain ⟨changed, out, t, run, chosen, body, profile, target, dims, width, height, diff⟩ :=
        Sizing.applyReport s l v (.Attachment id) b ended fresh
      simp only [V2.Size.State.select, Sizing.origin, pol, has, ite_true] at chosen dims diff
      have size : t = v.size := by
        cases t; rcases v with ⟨⟨_, _, _, _⟩, _, _⟩; simp [dimensions] at dims width height ⊢; scalar_tac
      refine ⟨out, ?_, body, ?_, ?_⟩
      · simp [issue run, diff, report, chosenRow, ne_comm, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
      · simp only [report, chosenRow, chosen, Option.isNone_none, ite_true, recPolicy]
      · simp [target, profile, size, report, chosenRow]

def processed (s : Session) (id : Std.U64) (v : entry.proto.message.Viewport) :=
  match plan s id v.intent with
  | .ignore => ignored s id v
  | .delay => applied s id v
  | .immediate => claimed s id v

theorem process (s : Session) (unique : clean s) (id : Std.U64) (v : entry.proto.message.Viewport) :
    processed s id v := by
  unfold processed
  split
  · rename_i h
    constructor
    · intro found arm
      simp [entry.size.submit, reportAction, h, action]
    · intro l body
      simp only [V2.Size.Window.receive, livePlan body id v, h]
  · exact submit s unique id v ‹_›
  · exact claim s unique id v ‹_›

end Submission

namespace Receive

def running (s : input.Session) : Bool :=
  liveEndpoint (path s).1

def outcome : core.result.Result input.Live (input.proto.message.ErrorCode × String) → Option Reply
  | .Ok _ => some (.Ok ())
  | .Err e => convert (.Err e)

theorem status (s : input.Session) :
    ∃ live, s.running = ok live ∧ outcome live = some (observedRunning (running s)) := by
  cases b : s.body <;> cases e : s.exited_at <;>
    simp [running, path, livePath, observedRunning, input.Session.running, outcome, convert, b, e,
      core.convert.IntoFrom.into, input.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      Rendezvous.bytesRoundtrip, V2.Input.notRunning] <;> rfl

theorem secondCheck (second : gate.Connection) (ch : Std.U32)
    (v : entry.proto.message.Viewport) (valid : V2.Size.valid (Sizing.report v).dimensions)
    (n : Nat) (sid : String)
    (allowed : V2.Access.channelWrite (Rendezvous.slot second ch) = .writable n sid)
    (sample : gate.Session → input.Session) :
    ∃ found answer out,
      second.writable ch = ok found ∧
      Admission.writeTarget found = .writable n sid ∧
      (sample ⟨sid⟩).running = ok answer ∧
      outcome answer = some (observedRunning (running (sample ⟨sid⟩))) ∧
      continueWith second ch (running (sample ⟨sid⟩)) (.Check v) = ok out ∧
      if running (sample ⟨sid⟩) then
        ∃ id session, out = .Report session id v ∧ id.val = n ∧ session.id = sid
      else out = .Error ch .NotRunning := by
  obtain ⟨found, write, same⟩ := Admission.write second ch
  obtain ⟨answer, run, adapted⟩ := status (sample ⟨sid⟩)
  have dims : V2.Size.valid (Sizing.dimensions v.size) := valid
  have target : Admission.writeTarget found = .writable n sid := same.trans allowed
  refine ⟨found, answer, ?_⟩
  cases found <;> simp [Admission.writeTarget] at target
  obtain ⟨h, j⟩ := target
  rename_i selected source
  subst n sid
  cases active : running (sample ⟨source.id⟩) <;>
    simp [Admission.writeTarget, continueWith, Sizing.checkSize, gate.Connection.after_size, Sizing.validation, dims, sizeAnswer, write, observedRunning, active, run, adapted]

theorem delivery (first second : gate.Connection) (ch : Std.U32)
    (v : entry.proto.message.Viewport) (valid : V2.Size.valid (Sizing.report v).dimensions)
    (present : V2.Channel.openNow (Rendezvous.slot first ch) = true)
    (n : Nat) (sid : String)
    (allowed : V2.Access.channelWrite (Rendezvous.slot second ch) = .writable n sid)
    (sample : gate.Session → input.Session) (locked : gate.Session → entry.size.Session)
    (unique : Submission.clean (locked ⟨sid⟩)) :
    let current := sample ⟨sid⟩
    ∃ answer out,
      current.running = ok answer ∧ outcome answer = some (observedRunning (running current)) ∧
      view first second ch (.Ok v) (running current) = ok out ∧
      if running current then
        ∃ id session, out = .Report session id v ∧ id.val = n ∧ session.id = sid ∧
          Submission.processed (locked session) id v
      else out = .Error ch .NotRunning := by
  intro current
  obtain ⟨_, answer, out, _, _, run, converted, checked, result⟩ :=
    secondCheck second ch v valid n sid allowed sample
  rw [view, firstCheck, present]
  simp only [ite_true, bind_ok]
  refine ⟨answer, out, run, converted, checked, ?_⟩
  split
  · rename_i active
    rw [ite_eq_left (show running (sample ⟨sid⟩) = true from active)] at result
    obtain ⟨id, ⟨actual⟩, reported, number, same⟩ := result
    change actual = sid at same
    subst actual
    exact ⟨_, _, reported, number, rfl, Submission.process _ unique _ _⟩
  · rename_i inactive
    rwa [ite_eq_right (show ¬ running (sample ⟨sid⟩) = true from inactive)] at result

end Receive

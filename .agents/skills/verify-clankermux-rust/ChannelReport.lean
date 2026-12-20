import ChannelInput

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

def applied (s : Session) (id : Std.U64) (v : entry.proto.message.Viewport) : Prop :=
    let now := Sizing.before s
    let report := Sizing.report v
    ∃ found left right updated next schedule,
      find s.attached.val id = ok found ∧
      now.viewers = left ++ (found.map Sizing.viewer).toList ++ right ∧
      entry.size.submit s found id v false = ok (next, updated, schedule) ∧
      updated = found.map (fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}) ∧
      (now.record id.val report.dimensions).viewers =
        left ++ (updated.map Sizing.viewer).toList ++ right ∧
      match s.body with
      | .Parked _ => next = s ∧ schedule = false
      | .Live l =>
        let window := V2.Size.Window.mk now (l.pending.map Sizing.pending) l.timer_running
        ∃ p, next = {s with body := .Live ⟨some p, true⟩} ∧
          window.submit id.val report =
            (⟨now.record id.val report.dimensions, some (Sizing.pending p), true⟩, schedule)

theorem submit (s : Session) (unique : clean s) (id : Std.U64) (v : entry.proto.message.Viewport) :
    applied s id v := by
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
    · simp [entry.size.submit, stored, Session.live_mut, body, queued]
    · rw [Sizing.recordViewport, ok.injEq] at stored
      exact (Prod.mk.inj stored).2.symm
    · exact congrArg (fun w => w.state.viewers) merged
    · have pending := congrArg V2.Size.Window.pending merged
      exact Prod.ext (congrArg (fun x => V2.Size.Window.mk (now.record id.val report.dimensions) x true)
        pending) rfl
  | Parked _ =>
    let updated := found.map fun a => {a with viewport := some ⟨v.size.cols, v.size.rows⟩}
    refine ⟨updated, s, false, got, exactRows, ?_, rfl, ?_, rfl, rfl⟩
    · simp [entry.size.submit, Sizing.recordViewport, Session.live_mut, body, updated]
    · simp only [List.map_append, List.mem_append, not_or] at solo
      have absent (xs : List V2.Size.Viewer) (miss : id.val ∉ xs.map V2.Size.Viewer.id) :
          xs.map (fun a => if a.id = id.val then {a with viewport := some report.dimensions} else a) = xs := by
        conv => rhs; rw [← List.map_id xs]
        apply List.map_congr_left
        intro a member
        exact ite_eq_right (fun same => miss (List.mem_map.mpr ⟨a, member, same⟩))
      rw [V2.Size.State.record]
      simp only [exactRows, List.map_append, absent left solo.1, absent right solo.2]
      cases found with
      | none => rfl
      | some a =>
        have idEq := source a rfl
        simp [updated, Sizing.viewer, Sizing.cells, report, Sizing.report, Sizing.dimensions, idEq]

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

theorem coalesced (first second : gate.Connection) (ch : Std.U32)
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
          Submission.applied (locked session) id v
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
    exact ⟨_, _, reported, number, rfl, Submission.submit _ unique _ _⟩
  · rename_i inactive
    rwa [ite_eq_right (show ¬ running (sample ⟨sid⟩) = true from inactive)] at result

end Receive

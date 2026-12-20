import PublicationSources
import V2.PublicationEffects

open Aeneas Aeneas.Std Result entry entry.journal.publication
open alloc.collections.vec_deque alloc.vec.into_iter

namespace Publication
open IteratorProof

def adds (s : Effects) (n : Notice) (out : Result Effects) : Prop :=
  ∃ t, out = ok t ∧ t.changed = s.changed ∧ t.offset = s.offset ∧
    t.notices.val = s.notices.val ++ [(s.offset, n)]

theorem callbacks (s : Effects) (report : ProgramStatus) (kind : PromptKind)
    (exit : Option Std.I32) (title body : String) (state : ProgressState) (n : Option Std.U8)
    (room : s.notices.val.length < Std.Usize.max) :
    let changed := {s with changed := true}
    s.title_changed = ok changed ∧ s.pwd_changed = ok changed ∧ s.reset = ok changed ∧
    s.semantic_prompt .InputStart = ok s ∧ s.semantic_prompt .CommandEnd = ok s ∧
    adds s (.Report report) (s.program_status report) ∧
    adds s (.PromptStart kind) (s.semantic_prompt (.PromptStart kind)) ∧
    adds s .CommandStarted (s.semantic_prompt .OutputStart) ∧
    adds s (.CommandEnded exit) (s.command_end exit) ∧
    adds s .Bell s.bell ∧
    adds s (.Notification title body) (s.desktop_notification title body) ∧
    adds s (.Progress state n) (s.progress_report state n) := by
  simp [Effects.title_changed, Effects.pwd_changed, Effects.reset, Effects.semantic_prompt, adds,
    Effects.command_end, Effects.bell, Effects.desktop_notification, Effects.progress_report,
    Effects.program_status, alloc.vec.Vec.push, Nat.succ_le_of_lt room]

open Session.flush.closure.Insts

theorem coalesce (previous : Option Nat) (now : Nat) :
    core.option.Option.is_some_and CoreOpsFunctionFnOnceTupleInstantBool previous now =
      ok (!V2.Publication.bellDue previous now) := by
  cases previous with
  | none => rfl
  | some t =>
    simp [core.option.Option.is_some_and, CoreOpsFunctionFnOnceTupleInstantBool.call_once,
      std.time.Instant.duration_since, BELL_COALESCE, core.time.Duration.from_millis,
      core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
      core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp,
      V2.Publication.bellDue]
    rw [Nat.compare_eq_lt]; omega

abbrev Output := V2.Publication.Action ProgramStatus PromptKind
abbrev View := V2.Publication.Effects ProgramStatus PromptKind

def action : Call → Option Output
  | .Mark .OutputStart none n => some (.markStart n.val)
  | .Mark .CommandEnd code n => some (.markEnd (code.map IScalar.val) n.val)
  | .Mark .. => none
  | .Report r now => some (.report r now)
  | .Prompt k n => some (.prompt k n.val)
  | .Emit e => some (.emit (project e))
  | .Announce => some .announce

structure Observation where
  offset : Std.U64
  notice : Notice
  changed : Bool
  tick : Nat

def reported : ProgressState → V2.Publication.Progress
  | .Remove => .remove
  | .Set => .set
  | .Error => .error
  | .Indeterminate => .indeterminate
  | .Pause => .pause

def signal (o : Observation) : Nat × V2.Publication.Notice ProgramStatus PromptKind :=
  (o.offset.val, match o.notice with
    | .Report r => .report r
    | .PromptStart k => .prompt k o.changed
    | .CommandStarted => .started o.changed
    | .CommandEnded e => .ended (e.map IScalar.val) o.changed
    | .Bell => .bell o.tick
    | .Notification title body => .notification title body
    | .Progress state n => .progress (reported state) (n.map UScalar.val))

def fits (o : Observation) : Prop :=
  match o.notice with
  | .Notification title body =>
    title.utf8ByteSize ≤ Std.U32.max ∧ body.utf8ByteSize ≤ Std.U32.max
  | _ => True

def changes (o : Observation) : List Bool :=
  match o.notice with
  | .PromptStart _ | .CommandStarted | .CommandEnded _ => [o.changed]
  | _ => []

def clock (o : Observation) : List Nat :=
  match o.notice with
  | .Bell => [o.tick]
  | _ => []

def supply (s : Session) (xs : List Observation) : Session :=
  {s with
    changes := {s.changes with items := xs.flatMap changes ++ s.changes.items}
    clock := {s.clock with items := xs.flatMap clock ++ s.clock.items}}

def tracks (s : Session) (v : View) : Prop :=
  s.events.items.map action = v.actions.map some ∧ s.last_bell = v.lastBell

abbrev It := IntoIter (Std.U64 × Notice)

theorem effectStep (s : Session) (v : View) (okState : tracks s v)
    (now : String) (o : Observation) (size : fits o) (it rest : It)
    (next : IteratorIntoIter.next it = ok (some (o.offset, o.notice), rest)) :
    let expected := V2.Publication.effect s.id now s.text_limit.val v (signal o)
    ∃ t, Session.flush_loop1.body now s.id it (supply s [o]) v.changed =
      ok (.cont (rest, t, expected.changed)) ∧ tracks t expected ∧
      t.id = s.id ∧ t.text_limit = s.text_limit ∧ t.changes = s.changes ∧ t.clock = s.clock := by
  obtain ⟨calls, last⟩ := okState
  obtain ⟨off, n, changed, tick⟩ := o
  simp only [Session.flush_loop1.body, next, bind_ok]
  cases n <;> simp only [fits] at size
  case' Notification title body =>
    simp [supply, Pages.truncate title s.text_limit size.1, Pages.truncate body s.text_limit size.2]
  case' Progress state value => cases state
  all_goals
    simp [supply, clock, changes, Session.apply_status_report, Session.mark, Session.prompt_started,
      Log.push, VecDeque.pop_front, VecDeque.push_back, core.option.Option.unwrap,
      alloc.string.String.Insts.CoreCloneClone.clone, coalesce, signal, V2.Publication.effect,
      tracks, project, action, calls, last, progress, reported]
  split <;> simp_all [action, project]

theorem progressLimit (s : Session) (v : View) (okState : tracks s v)
    (now : String) (offset : Std.U64) (state : ProgressState) (n : Option Std.U8)
    (it rest : It)
    (next : IteratorIntoIter.next it = ok (some (offset, .Progress state n), rest)) :
    let e := V2.Publication.Event.progress s.id (reported state) (n.map UScalar.val)
    ∃ t, Session.flush_loop1.body now s.id it s v.changed = ok (.cont (rest, t, v.changed)) ∧
      t.events.items.map action = v.actions.map some ++ [some (.emit e)] ∧
      (e.valid ↔ ∀ k ∈ n, k.val ≤ 100) := by
  dsimp only
  let o : Observation := ⟨offset, .Progress state n, false, 0⟩
  obtain ⟨t, step, ⟨acts, _⟩, _⟩ := effectStep s v okState now o trivial it rest next
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [supply, changes, clock, o, signal, V2.Publication.effect] using step
  · simpa [o, signal, V2.Publication.effect] using acts
  · simp [V2.Publication.Event.valid]

def input (o : Observation) := (o.offset, o.notice)

private theorem flushLoop (s : Session) (v : View) (okState : tracks s v)
    (xs : List Observation) (sizes : ∀ o ∈ xs, fits o) (it : It)
    (items : it.val = xs.map input) (now : String) :
    let expected := (xs.map signal).foldl (V2.Publication.effect s.id now s.text_limit.val) v
    ∃ t, Session.flush_loop1 it (supply s xs) v.changed now s.id = ok (t, expected.changed) ∧
      tracks t expected ∧ t.id = s.id ∧ t.text_limit = s.text_limit ∧
      t.changes = s.changes ∧ t.clock = s.clock := by
  induction xs generalizing s v it with
  | nil =>
    unfold Session.flush_loop1
    rw [loop.eq_1]
    simp [Session.flush_loop1.body, nextEmpty it items, supply, okState]
  | cons o xs ih =>
    rw [List.map_cons] at items
    have le : (xs.map input).length ≤ Std.Usize.max := by
      have bound := (show alloc.vec.Vec _ from it).slice.property
      change it.val.length ≤ Std.Usize.max at bound
      rw [items] at bound
      exact Nat.le_trans (Nat.le_succ _) bound
    let rest := iterOf (xs.map input) le
    have pieces : supply s (o :: xs) = supply (supply s xs) [o] := by simp [supply]
    obtain ⟨t, step, tracks', id, limit, more, ticks⟩ :=
      effectStep (supply s xs) v okState now o (sizes o (by simp)) it rest (nextSome it items le)
    let back := { t with changes := s.changes, clock := s.clock }
    have supplyBack : supply back xs = t := by
      change {t with changes := (supply s xs).changes, clock := (supply s xs).clock} = t
      rw [← more, ← ticks]
    have moreSteps := ih back _ tracks' (fun a h => sizes a (by simp [h])) rest
      (by simp [rest, iterOf])
    rw [supplyBack] at moreSteps
    change t.id = s.id at id
    change t.text_limit = s.text_limit at limit
    simp only [back, id, limit] at moreSteps
    unfold Session.flush_loop1
    rw [loop.eq_1]
    rw [show (supply s xs).id = s.id by rfl] at step
    simp only [pieces, List.map_cons, List.foldl_cons, step, bind_ok]
    exact moreSteps

theorem flush (s : Session) (v : View) (okState : tracks s v)
    (xs : List Observation) (sizes : ∀ o ∈ xs, fits o)
    (notices : alloc.vec.Vec (Std.U64 × Notice)) (items : notices.val = xs.map input) (now : String) :
    let expected := V2.Publication.flush s.id now s.text_limit.val v (xs.map signal)
    ∃ t, (supply s xs).flush notices v.changed now = ok t ∧
      t.last_bell = expected.1 ∧ t.events.items.map action = expected.2.map some ∧
      t.id = s.id ∧ t.text_limit = s.text_limit ∧ t.changes = s.changes ∧ t.clock = s.clock := by
  let it : It := notices
  have start : alloc.vec.IntoIteratorVec.into_iter notices = ok it := rfl
  obtain ⟨t, looped, ⟨calls, last⟩, id, limit, more, ticks⟩ := flushLoop s v okState xs sizes it items now
  have other : Session.flush_loop0 it (supply s xs) v.changed now s.id =
      Session.flush_loop1 it (supply s xs) v.changed now s.id := by rfl
  have same : (supply s xs).id = s.id := rfl
  simp only [Session.flush, alloc.vec.Vec.is_empty, bind_ok, same, alloc.string.String.Insts.CoreCloneClone.clone,
    start, other, looped, V2.Publication.flush, V2.Publication.finish]
  split
  next empty =>
    have nil : xs = [] := by simpa [items] using empty
    subst xs
    obtain ⟨prior, bell⟩ := okState
    cases h : v.changed <;>
      simp_all [Session.announce, VecDeque.push_back, action, supply]
  next =>
    split <;> simp_all [Session.announce, VecDeque.push_back, action]

end Publication

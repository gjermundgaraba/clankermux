import V2.Withdrawal
import ActivationProof
import PagesObservation
import PublicationSources
import Resize

open Aeneas Aeneas.Std Result entry
open V2.Withdrawal

namespace Withdrawal

def terminal (s : pages.Session) : proto.message.Size :=
  match s.body with
  | .Live l => ⟨l.term.columns, l.term.lines, none, none⟩
  | .Parked p => ⟨p.cols, p.rows, none, none⟩

def project (s : pages.Session) (resized : Bool) : size.Session :=
  ⟨⟨terminal s, none, none, resized, false⟩, s.exited_at,
   match s.body with
   | .Live _ => .Live ⟨none, false⟩
   | .Parked _ => .Parked (),
   .from (s.attached.val.map (fun a => ⟨a.id, a.viewport, a.read_only⟩)) (by simp),
   s.size_policy, s.size_owner⟩

def observe (s : pages.Session) : activation.Session :=
  ⟨s.exited_at, match s.body with
    | .Live l => .Live ⟨l.stream⟩
    | .Parked _ => .Parked (),
   .from (s.attached.val.map pages.Attachment.id) (by simp)⟩

theorem start (s : pages.Session) (resized : Bool) :
    Sizing.before (project s resized) = sizing (Pages.full s) ∧
    Sizing.running (project s resized) = ((Pages.full s).status == .running) := by
  rcases s with ⟨_, _, _, _, _, _, stamp, _, _, _, _, _, _, _, body⟩
  cases body <;> cases stamp <;>
    simp [Sizing.before, Sizing.state, Sizing.viewer, Sizing.dimensions, project, terminal, Pages.full,
      sizing, Function.comp_def, Sizing.running, V2.Status.ofObservation]

theorem last (s : pages.Session) :
    activation.last (observe s) = ok (V2.Activation.parkCandidate (Pages.full s).status
      (Pages.full s).attachments.length) := by
  rw [ActivationProof.lastViewer]
  cases h : s.body <;> simp [observe, h, Pages.full, ActivationProof.status]

theorem rows (s : pages.Session) (id : Std.U64) :
    ∃ u, activation.fields s id = ok u ∧
      u.body = s.body ∧ u.exited_at = s.exited_at ∧
      Pages.full u = retain (Pages.full s) id.val := by
  let xs := s.attached.val.filter (fun a => a.id != id)
  have fit : xs.length ≤ Std.Usize.max := (List.length_filter_le _ _).trans s.attached.property
  let owner := if s.size_owner = some id then none else s.size_owner
  refine ⟨{s with attached := .from xs fit, size_owner := owner}, ?_, rfl, rfl, ?_⟩
  · simp only [activation.fields, alloc.vec.Vec.retain, bind_tc_eq, bind_ok, Sizing.ownerEq,
      activation.fields.closure.Insts.CoreOpsFunctionFnMutTupleShared1AttachmentBool.call_mut,
      filterOk, decide_eq_true_eq]
    rw [dite_eq_left fit]
    by_cases h : s.size_owner = some id <;> simp [h, owner, xs]
  · have same (x y : Std.U64) : (x.val != y.val) = (x != y) := by simp [bne, Sizing.eqID]
    simp only [Pages.full, retain, xs, alloc.vec.Vec.from_val, List.filter_map, Function.comp_def, same]
    unfold owner
    rw [Sizing.dropOwner]
    rfl

theorem withdraw (s : pages.Session) (t : activation.Task) (resized : Bool) :
    let view := Pages.full s
    let id := t.id.val
    ∃ d u,
      t.withdraw (project s resized) = ok ((true, .Release), d) ∧
      activation.fields s t.id = ok u ∧ Pages.full u = retain view id ∧ u.body = s.body ∧
      d.trace.target.map Sizing.dimensions = target view id ∧
      (∀ request, d.trace.target = some request → request.cell_width = none ∧ request.cell_height = none) ∧
      Sizing.proposed d = {sizing (Pages.full u) with current := (target view id).getD ⟨view.cols, view.rows⟩} ∧
      activation.last (observe u) = ok (requestPark view id) := by
  intro view id
  obtain ⟨d, call, proposed, hits, clean, _, _⟩ := Sizing.close (project s resized) t.id rfl
  obtain ⟨u, fields, body, _, same⟩ := rows s t.id
  obtain ⟨size, running⟩ := start s resized
  rw [size, running, after] at proposed
  rw [size, running] at hits
  refine ⟨d, u, by simp [activation.Task.withdraw, call], fields, same, body, ?_, clean, ?_, ?_⟩
  · rw [hits]
    change _ = target (Pages.full s) t.id.val
    simp only [V2.Withdrawal.target, sizing, V2.Size.State.close, retain, V2.Size.State.target,
      List.filter_map, Function.comp_def, ↓reduceIte]
    rfl
  · rw [same]; exact proposed
  · rw [last, same]; rfl

open entry.journal.publication

theorem announcement (u : pages.Session) (valid : Pages.Valid u) (id : Std.U64)
    (pending : Pending) (events : alloc.vec.Vec proto.message.Event) (cause : End) :
    ∃ info flushed next,
      activation.summary u = ok info ∧ Pages.project info = (Pages.full u).view false ∧
      pending.emit_all events = ok flushed ∧
      Task.closed ⟨flushed, id⟩ cause info = ok next ∧
      next.registry.items.map Publication.project =
        pending.items.map Publication.project ++ events.val.map Publication.project ++
          V2.Publication.close ((Pages.full u).view false) id.val (Publication.ending cause) := by
  obtain ⟨info, summary, view⟩ := Pages.session u valid false
  obtain ⟨next, close, _, observed⟩ :=
    Publication.closing ⟨Publication.append pending events.val, id⟩ info cause
  refine ⟨info, _, next, ?_, view, Publication.emitAll pending events, close, ?_⟩
  · rw [activation.summary, summary]
  rw [observed, view]
  simp [Publication.append]

end Withdrawal

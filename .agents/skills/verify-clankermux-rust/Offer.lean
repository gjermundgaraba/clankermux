import StreamProof
import OpenProof
import PagesObservation
import SnapshotCapture

open Aeneas Aeneas.Std Result entry proto.message
open V2.Opening
namespace OpenProof

theorem proposal {s : pages.Session} (valid : Pages.Valid s) (inc : String) (p : Open) :
    ∃ out, opening.offer ⟨inc⟩ p s = ok out ∧
      let decision := candidate inc (Pages.coords s.body).marker (input p).resume
      match out with
      | .Ok resume => decision = .ok (resume.map cursor)
      | .Err (code, _) => code = .InvalidRequest ∧ decision = .error .invalidRequest := by
  obtain ⟨c, call, eq⟩ := Pages.cursor s valid
  have marker : c.marker.val = (Pages.coords s.body).marker := congrArg V2.Cursor.marker eq
  unfold opening.offer
  cases h : p.resume with
  | none => simp [entry.core.option.Option.filter, candidate, input, h]
  | some a =>
    by_cases same : a.incarnation = inc
    · simp [entry.core.option.Option.filter, same, h,
        opening.offer.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResumeBool.call_once,
        opening.offer.closure_1.Insts.CoreOpsFunctionFnOnceTupleResumeStreamCursor.call_once,
        opening.offer.closure_2.Insts.CoreOpsFunctionFnOnceTupleStreamCursorBool.call_once,
        alloc.string.String.Insts.CoreCmpPartialEqString.eq, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        call, input, candidate, ← marker]
      split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> simp [cursor, StreamProof.cursor]
      assumption
    · simp [entry.core.option.Option.filter, same, h, input, candidate,
        opening.offer.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResumeBool.call_once,
        alloc.string.String.Insts.CoreCmpPartialEqString.eq]

def channelHandle (h : gate.opened.Handle) : gate.Handle :=
  ⟨h.id, h.read_only, h.session, h.close, h.ended, h.task⟩

theorem handle (s : pages.Session) (p : Open) (id sender : Std.U64) (ended task : Bool) :
    ∃ h, gate.opened.create ⟨s.id⟩ id (gated p) sender ended task = ok h ∧ h.id = id ∧ h.close = sender ∧
      _root_.Admission.handle (channelHandle h) = ⟨some s.id, p.read_only, task, ended⟩ := by
  simp [gate.opened.create, channelHandle, alloc.sync.Arc.downgrade, _root_.Admission.handle, gated]

theorem restored (t : opening.Task) {s : pages.Session} {park} (body : s.body = .Parked park)
    (proposal : Option StreamCursor) : t.start s proposal = ok (false, t) := by
  cases proposal <;>
    simp [opening.Task.start, opening.Task.resume_session, snapshot_capture.Session.live, body,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

private theorem thenSession (t : opening.Task) {s : pages.Session} {l} (body : s.body = .Live l)
    (resume : StreamCursor) (yes : Bool) (read : reconnect.resume_session ⟨l.stream⟩ resume = ok yes)
    (session : proto.message.Session) (view : s.to_proto false = ok session) :
    t.resume_session s resume = ok (if yes then some session else none) := by
  let cont := entry.opening.Task.resume_session.closure.Insts.CoreOpsFunctionFnOnceTupleSession
  let next := fun b => core.bool.Bool.then cont b s
  have rel : t.resume_session s resume = (reconnect.resume_session ⟨l.stream⟩ resume >>= next) := by
    simp only [opening.Task.resume_session, snapshot_capture.Session.live, body, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, reconnect.resume_session,
      next, cont, bind_tc_eq, Std.bind_assoc]
  rw [rel, read]
  cases yes <;> simp [next, cont, core.bool.Bool.then,
    opening.Task.resume_session.closure.Insts.CoreOpsFunctionFnOnceTupleSession.call_once, view]

theorem later {s : pages.Session} {l} (live : s.body = .Live l)
    (valid : Pages.Valid s) {c k xs ms} (r : Reachable c k xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (t : opening.Task)
    (offer : Option StreamCursor) (seq : ∀ p ∈ offer, p.marker.val ≤ ms.length) :
    let h := StreamProof.history xs ms
    let lost := h.minimumTail c.val k.val
    match h.bootstrap lost (offer.map cursor) with
    | .snapshot _ => t.start s offer = ok (false, t)
    | .resume chosen => ∃ p session,
      offer = some p ∧ cursor p = chosen ∧ Pages.project session = (Pages.full s).view false ∧
      t.start s offer = ok (true, { t with cursor := p, packet := some (.Attached, t.channel, ⟨p.offset, p.marker, session.cols, session.rows, session, none⟩) }) := by
  cases offer with
  | none => rfl
  | some p =>
    obtain ⟨session, get, image⟩ := Pages.session s valid false
    let probe : entry.Task := ⟨p, 1#usize, t.channel⟩
    obtain ⟨yes, pos, check, _, choice, _⟩ :=
      StreamProof.select r fits l.stream.ring.splitAt probe (seq p (by simp))
    have seen := thenSession t live p yes check session get
    simp only [Option.map_some, show cursor p = StreamProof.cursor probe.cursor from rfl, choice]
    cases yes
    · simp [opening.Task.start, seen]
    · refine ⟨p, session, rfl, rfl, image, ?_⟩
      simp [opening.Task.start, seen, attached]

end OpenProof

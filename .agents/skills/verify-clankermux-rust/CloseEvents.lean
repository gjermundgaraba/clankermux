import Withdrawal
import AttachmentEnd

open Aeneas Aeneas.Std Result entry entry.journal.publication V2.Withdrawal
namespace Withdrawal

def error : closing.proto.message.ErrorCode → proto.message.ErrorCode
  | .ProtocolError => .ProtocolError
  | .VersionMismatch => .VersionMismatch
  | .InvalidRequest => .InvalidRequest
  | .LimitExceeded => .LimitExceeded
  | .NoSuchSession => .NoSuchSession
  | .NoSuchAttachment => .NoSuchAttachment
  | .NotRunning => .NotRunning
  | .Running => .Running
  | .SignalFailed => .SignalFailed
  | .EngineMismatch => .EngineMismatch
  | .ChannelInUse => .ChannelInUse
  | .ReadOnly => .ReadOnly
  | .InputOverflow => .InputOverflow
  | .TooSlow => .TooSlow
  | .Cancelled => .Cancelled
  | .ScopeUnavailable => .ScopeUnavailable
  | .Internal => .Internal

theorem errorTag (e : closing.proto.message.ErrorCode) :
    (error e).read_discriminant = e.read_discriminant := by
  cases e <;> rfl

def convert : closing.End → End
  | .Disconnected => .Disconnected
  | .Frame (.Error e msg) => .Frame (.Error (error e) msg)
  | .Frame (.Closed c) =>
    let reason : proto.message.ClosedReason := match c.reason with
      | .Closed => .Closed
      | .Detached => .Detached
      | .Stopping => .Stopping
      | .Removed => .Removed
    .Frame (.Closed ⟨reason, c.message⟩)

abbrev notice := AttachmentEnd.notice (Publication.error ∘ error)

theorem winner (head : Option closing.Ending) :
    ∃ e, closing.End.received head = ok e ∧ Publication.ending (convert e) = published (head.map notice) := by
  rcases head with _ | (⟨_|_|_|_,_⟩ | _) <;> exact ⟨_, rfl, rfl⟩

def recorded (s : pages.Session) (id : Std.U64) (head : Option closing.Ending)
    (mailbox : List closing.Ending) (pending : Pending) (events : alloc.vec.Vec proto.message.Event) :=
  let first := head.map notice
  let view := (Pages.full s).view false
  let tail := mailbox.filter AttachmentEnd.queuedError
  let frames := (head.toList ++ tail).map notice
  ∃ e removed info flushed next,
    closing.End.received head = ok e ∧ closing.winner e = ok (removed, head) ∧
    AttachmentEnd.drain mailbox = ok tail ∧
    frames = V2.AttachmentEnd.endingFrames first (mailbox.map notice) ∧
    activation.summary s = ok info ∧ Pages.project info = view ∧
    pending.emit_all events = ok flushed ∧ Task.closed ⟨flushed, id⟩ (convert e) info = ok next ∧
    next.registry.items.map Publication.project =
      pending.items.map Publication.project ++ events.val.map Publication.project ++
        V2.Publication.close view id.val (published first) ∧
    (removed = true ↔ V2.Publication.close view id.val (published first) =
      [.attachmentClosed s.id id.val (published first).reason])

theorem received (s : pages.Session) (valid : Pages.Valid s) (id : Std.U64)
    (head : Option closing.Ending) (mailbox : List closing.Ending)
    (pending : Pending) (events : alloc.vec.Vec proto.message.Event) :
    recorded s id head mailbox pending events := by
  obtain ⟨e, removed, first, selected, hidden, tail, frames, _⟩ :=
    AttachmentEnd.received (Publication.error ∘ error) head mailbox
  obtain ⟨actual, seen, ending⟩ := winner head
  cases ok_injective (first.symm.trans seen)
  obtain ⟨info, flushed, next, summary, value, calls, published, observed⟩ :=
    announcement s valid id pending events (convert e)
  rw [ending] at observed
  exact ⟨e, removed, info, flushed, next, first, selected, tail, frames, summary, value,
    calls, published, observed, hidden.trans (suppress _ _ _).symm⟩

theorem settled (s : pages.Session) (t : activation.Task) (valid : Pages.Valid s)
    (quiet : target (Pages.full s) t.id.val = none) :
    let view := Pages.full s
    let id := t.id.val
    ∃ d u,
      t.withdraw (project s false) = ok ((true, .Release), d) ∧ d.trace.target = none ∧
      activation.fields s t.id = ok u ∧ Pages.full u = retain view id ∧ u.body = s.body ∧
      activation.last (observe u) = ok (requestPark view id) ∧
      ∀ head mailbox pending events, recorded u t.id head mailbox pending events := by
  obtain ⟨d, u, call, fields, same, body, hits, _, _, last⟩ := withdraw s t false
  have validNow : Pages.Valid u := by
    constructor
    · rw [body]; exact valid.titleLen
    · rw [body]; exact valid.pathLen
    · rw [body]; exact valid.ring
    · rw [body]; exact valid.offset
  rw [quiet] at hits
  exact ⟨d, u, call, Option.map_eq_none_iff.mp hits, fields, same, body,
    last, received u validNow t.id⟩

def observed (u v : pages.Session) (stream : entry.stream.Stream) (size : V2.Size.Dimensions) :=
  v.id = u.id ∧ v.attached = u.attached ∧ v.size_owner = u.size_owner ∧
  v.size_policy = u.size_policy ∧ v.exited_at = u.exited_at ∧
  ∃ l, v.body = .Live l ∧ l.stream = stream ∧
    size = ⟨l.term.columns.val, l.term.lines.val⟩

theorem resized (s : pages.Session) (t : activation.Task) {goal}
    (requested : target (Pages.full s) t.id.val = some goal)
    {screen : pages.Live} (body : s.body = .Live screen)
    {engine : resize.Session} {l : resize.Live} (running : engine.body = .Live l)
    (shape : Resize.current l.term = ⟨screen.term.columns.val, screen.term.lines.val⟩)
    (stream : screen.stream = l.stream)
    {c limit bytes markers} (history : Reachable c limit bytes markers screen.stream)
    (total : UScalar.inBounds .U64 bytes.length)
    (seq : UScalar.inBounds .U64 (markers.length + 1))
    (room : UScalar.inBounds .Usize
      (markers.length - expired (bytes.length - c.val) limit.val markers + 1))
    (revision : UScalar.inBounds .U64 (engine.revision.val + 1)) :
    let original := (sizing (Pages.full s)).current
    let writes := if l.term.fail then [] else V2.Size.changes original goal
    ∃ d u request result next,
      t.withdraw (project s (!writes.isEmpty)) = ok ((true, .Release), d) ∧
      activation.fields s t.id = ok u ∧ Pages.full u = retain (Pages.full s) t.id.val ∧
      d.trace.target = some request ∧ Sizing.dimensions request = goal ∧
      activation.last (observe u) = ok false ∧
      engine.resize_to request.cols request.rows none none = ok (!writes.isEmpty, result) ∧
      result.revision.val = engine.revision.val + writes.length ∧ result.body = .Live next ∧
      Reachable c limit bytes (markers ++ writes.map (fun _ =>
        ⟨markers.length + 1, bytes.length, .Resized request.cols request.rows⟩)) next.stream ∧
      ∀ (after : pages.Session), Pages.Valid after →
        observed u after next.stream (if writes.isEmpty then original else goal) →
        activation.last (observe after) = ok false ∧
        (Pages.full after).attachments = (Pages.full u).attachments ∧
        ∀ head mailbox pending events, recorded after t.id head mailbox pending events := by
  intro original writes
  obtain ⟨d, u, call, fields, same, _, hits, clean, _, last⟩ := withdraw s t (!writes.isEmpty)
  obtain ⟨request, asked, size⟩ := Option.map_eq_some_iff.mp (hits.trans requested)
  obtain ⟨cw, ch⟩ := clean request asked
  have never : requestPark (Pages.full s) t.id.val = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [noResize yes] at requested
    contradiction
  rw [never] at last
  rw [stream] at history
  obtain ⟨result, next, resultBody, step, rev, marked⟩ :=
    Resize.marker running history total seq room revision request
  have current : Resize.current l.term = original := by
    rw [shape]; simp [original, sizing, Pages.full, body]
  rw [current, size] at step rev marked
  rw [cw, ch] at step
  refine ⟨d, u, request, result, next, call, fields, same, asked, size, last, step, rev, resultBody, marked, ?_⟩
  intro after valid observedNow
  obtain ⟨_, rows, _, _, _, _⟩ := observedNow
  have survivors : (Pages.full after).attachments = (Pages.full u).attachments := by
    simp [Pages.full, rows]
  refine ⟨?_, survivors, received after valid t.id⟩
  have nonempty : (Pages.full u).attachments ≠ [] := by
    rw [same]
    intro empty
    simp [V2.Withdrawal.target, sizing, V2.Size.State.target, V2.Size.smallest, empty] at requested
  rw [Withdrawal.last, survivors]
  simp [V2.Activation.parkCandidate, nonempty]

end Withdrawal

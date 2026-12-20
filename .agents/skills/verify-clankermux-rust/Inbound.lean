import Accepted
import PagesDispatch
import PublicationSources

open Aeneas Aeneas.Std Result entry proto.message V2.Opening
namespace OpenProof

def Keyed (r : pages.Registry) : Prop :=
  ∀ pair ∈ r.state.sessions.val, ∀ s ∈ Pages.terminal pair.2, s.id = pair.1

theorem lookupId {r : pages.Registry} (keys : Keyed r) (id : String) :
    ∀ s ∈ Pages.lookup r.state id, s.id = id := by
  intro s present
  obtain ⟨row, hit, selected⟩ := Option.bind_eq_some_iff.mp present
  have key := List.find?_some hit
  exact (keys _ (List.mem_of_find?_eq_some hit) _ selected).trans (eq_of_beq key)

def SameTarget (site : Site) (r : pages.Registry) (id : String) : Prop :=
  site.found.map (fun t => t.actual.id) = (Pages.lookup r.state id).map pages.Session.id

theorem selected {site : Site} {r : pages.Registry} (keys : Keyed r)
    {p : Open} (same : SameTarget site r p.session) :
    ∃ reply, r.get p.session = ok reply ∧
      match reply with
      | .Err (code, detail) => site.found = none ∧ lookup site.found.isSome = .Err (code, detail)
      | .Ok s => s.id = p.session ∧ lookup site.found.isSome = .Ok () ∧
        ∃ current, site.found = some current ∧ current.actual.id = p.session := by
  refine ⟨_, (Pages.get r p.session).1, ?_⟩
  unfold SameTarget at same
  cases h : Pages.lookup r.state p.session with
  | none =>
    simp [h] at same
    exact ⟨same, by rw [same]; rfl⟩
  | some s =>
    have key := lookupId keys _ s h
    cases seen : site.found with
    | none => simp [h, seen] at same
    | some t =>
      simp [seen, h] at same
      exact ⟨key, rfl, t, rfl, same.trans key⟩

theorem allowed {site : Site} {p : Open} {a issued} (okRequest : Authorized site p (.ok a) issued) :
    ∃ effective t proposal, effective.session = p.session ∧
      site.conn.open_access site.ch (gated p) = ok (.Ok (gated effective)) ∧
      site.found = some t ∧
      opening.Connection.validate ⟨none⟩ site.ch effective ⟨site.hello⟩
        (toStr site.expected site.bound) (.Ok ()) none = ok (⟨none⟩, searched (input effective)) ∧
      opening.capacity t.count site.limit site.id none = ok (.Ok (), some site.id) ∧
      opening.offer ⟨site.inc⟩ effective t.actual = ok (.Ok proposal) ∧
      Observed effective t.running site.id proposal (.ok a) := by
  obtain ⟨reply, call, auth⟩ := okRequest
  cases reply with
  | Err e => exact False.elim (by cases auth.2.2)
  | Ok q =>
    obtain ⟨same, c, valid, more⟩ := auth
    cases c with
    | mk writer =>
      cases writer with
      | some err =>
        rcases err with ⟨ch, code⟩
        cases code <;> simp at more
      | none =>
        obtain ⟨_, t, found, cap, room, admitted⟩ := more
        rw [found] at valid
        cases cap with
        | Err e => exact False.elim (by cases admitted.2.1)
        | Ok _ =>
          obtain ⟨candidate, read, allowed⟩ := admitted
          cases candidate with
          | Err e => exact False.elim (by cases allowed.2.1)
          | Ok proposal =>
            rw [same] at call
            exact ⟨{p with read_only := q.read_only}, t, proposal, rfl, call, found, valid, room, read, allowed⟩

theorem success {site : Site} {p : Open} {slot : Slot} {a}
    (success : process site.ctx slot false (some (input p)) (site.found.map Target.view) = .ok a) :
    Authorized site p (.ok a)
      (preflight site.ctx slot false (some (input p)) (site.found.map Target.view)).toOption.isSome := by
  have canEnter : slot ≠ .occupied := by
    intro busy
    rw [reused _ _ _ _ _ busy] at success
    contradiction
  have h := entered site false (.Ok p) slot canEnter
  rw [show request (.Ok p) = some (input p) from rfl, success] at h
  obtain ⟨reply, payload, decoded, rest⟩ := h
  simp [opening.Connection.decode] at decoded
  obtain ⟨rfl, rfl⟩ := decoded
  exact rest

open journal.publication (opened)

def eventView (s : pages.Session) (pending : alloc.vec.Vec Event) : journal.publication.Attached :=
  ⟨s.id, .from (s.attached.val.map (fun a => ⟨a.client⟩)) (by simp), pending⟩

theorem event {s u : pages.Session} (row : pages.Attachment)
    (insert : u.attached.val = s.attached.val ++ [row]) {info : V2.AttachmentInfo}
    (projected : Pages.attachment (Pages.viewer row) = info)
    (pending : alloc.vec.Vec Event) (room : pending.val.length < Std.Usize.max) :
    ∃ next, opened (eventView u pending) row.id ⟨row.read_only⟩ = ok next ∧
      next.events.val.map Publication.project = pending.val.map Publication.project ++
        [.attachmentOpened u.id info.channel info.client info.readOnly] := by
  have last : (eventView u pending).attached.val.getLast? = some ⟨row.client⟩ := by
    simp [eventView, insert]
  obtain ⟨t, call, _, _, added⟩ :=
    Publication.opening (eventView u pending) row.id ⟨row.read_only⟩ _ last room
  subst info
  exact ⟨t, call, added⟩

theorem joined {site : Site} {r : pages.Registry} (keys : Keyed r)
    {p : Open} (same : SameTarget site r p.session) {slot : Slot} {a}
    (passed : process site.ctx slot false (some (input p)) (site.found.map Target.view) = .ok a)
    {n} (claimed : RegistryIds.After n site.id) (clock : String) (sender : Std.U64)
    (space : ∀ t ∈ site.found, t.actual.attached.val.length < Std.Usize.max)
    (text : site.peer.name.utf8ByteSize ≤ Std.U32.max)
    (version : site.peer.version.utf8ByteSize ≤ Std.U32.max) :
    let info := register (Registry.reservation n) ⟨site.peer.name, site.peer.version⟩ a.readOnly clock
    ∃ s t effective proposal u,
      r.get p.session = ok (.Ok s) ∧ s.id = p.session ∧
      site.found = some t ∧ t.actual.id = p.session ∧
      site.conn.open_access site.ch (gated p) = ok (.Ok (gated effective)) ∧
      opening.capacity t.count site.limit site.id none = ok (.Ok (), some site.id) ∧
      opening.offer ⟨site.inc⟩ effective t.actual = ok (.Ok proposal) ∧
      Observed effective t.running site.id proposal (.ok a) ∧
      opening.register t.actual site.id effective site.peer clock sender false = ok ((site.id, sender, false), u) ∧
      (Pages.full u).attachments = (Pages.full t.actual).attachments ++ [info] ∧
      (∀ pending : alloc.vec.Vec Event, pending.val.length < Std.Usize.max →
        ∃ next, opened (eventView u pending) site.id ⟨effective.read_only⟩ = ok next ∧
          next.events.val.map Publication.project = pending.val.map Publication.project ++
            [.attachmentOpened a.session info.channel info.client info.readOnly]) ∧
      ∃ task, activation.begin site.registry site.id site.ch proposal = ok (task, proposal) ∧
        task.channel = site.ch ∧ task.max_frame.val = V2.cap site.conn.registry.config.limits.max_frame.val Std.Usize.max ∧
        a.resume = proposal.map cursor ∧
        ∀ ended completed, ∃ h,
          gate.opened.create ⟨u.id⟩ site.id (gated effective) sender ended completed = ok h ∧
          gate.opened.finish site.ch (.Ok h) = ok (.Insert site.ch h) ∧
          h.id = site.id ∧ h.close = sender ∧
          _root_.Admission.handle (channelHandle h) = {a.handle with finished := completed, ending := ended} := by
  obtain ⟨effective, t, proposal, sid, permit, found, _, room, offer, observed⟩ :=
    allowed (success passed)
  obtain ⟨reply, get, linked⟩ := selected (p := p) keys same
  cases reply with
  | Err e => simp [found] at linked
  | Ok s =>
    obtain ⟨key, _, target, current, eq⟩ := linked
    rw [found] at current
    cases current
    obtain ⟨u, row, limit, _, entered, sid, rows, rowId, projection, full, begin, width, resume, handle⟩ :=
      accepted claimed t.actual effective site.peer clock sender (eq.trans sid.symm) (space t found)
        text version site.registry site.ch observed
    refine ⟨s, t, effective, proposal, u, get, key, found, eq, permit, room, offer, observed,
      entered, full, ?_, _, begin, rfl, width, resume, ?_⟩
    · intro pending bounded
      have ro : row.read_only = effective.read_only := by
        obtain ⟨o, a', _, same, _, read, _⟩ := observed
        cases same
        exact (congrArg V2.AttachmentInfo.readOnly projection).trans read
      rw [← sid, ← ro, ← rowId]
      exact event row rows projection pending bounded
    · intro ended completed
      obtain ⟨h, make, rest⟩ := handle ended completed
      exact ⟨h, make, rfl, rest⟩

end OpenProof

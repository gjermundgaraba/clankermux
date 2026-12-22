import ChannelInstall
import ChannelInput
import V2.Scoped

open Aeneas Aeneas.Std Result
open OpenProof V2.Opening V2.Client.Scoped

namespace ScopedEntry

structure Ready (site : Site) (p : entry.proto.message.Open) (target : Target) (n : Nat) : Prop where
  source : ∃ r, Keyed r ∧ SameTarget site r p.session
  found : site.found = some target
  free : Slots.state site = .free
  access : site.ctx.authority = .interact (some p.session)
  engine : site.ctx.engine = some site.ctx.expected
  space : target.view.count < site.ctx.limit
  usable : (input p).viewport.any (fun v => decide (¬ V2.Size.valid v.dimensions)) = false
  writable : p.read_only = false
  counter : RegistryIds.After n site.id
  room : target.actual.attached.val.length < Std.Usize.max
  peerName : site.peer.name.utf8ByteSize ≤ Std.U32.max
  version : site.peer.version.utf8ByteSize ≤ Std.U32.max

variable {site : Site} {p : entry.proto.message.Open} {target : Target} {n : Nat}

structure Installed (site : Site) (p : entry.proto.message.Open) (target : Target) (n : Nat)
    (a : V2.Opening.Admission) (next : gate.Connection) (task : entry.activation.Task)
    (resume : Option entry.proto.message.StreamCursor) (current : entry.pages.Session)
    (clock : String) (sender : Std.U64) : Prop where
  valid : Pages.Valid current
  updated : current = {target.actual with attached := current.attached}
  row : ∃ attachment, current.attached.val = target.actual.attached.val ++ [attachment] ∧
    attachment.id = site.id ∧ attachment.since = clock
  calls : ∃ effective first h,
    Slots.Started site n p a target effective resume task ∧
    entry.opening.register target.actual site.id effective site.peer clock sender false =
      ok ((site.id, sender, false), current) ∧ current.id = p.session ∧
    (Slots.erase site.conn site.ch).collect = ok first ∧
    gate.opened.create ⟨a.session⟩ site.id (gated effective) sender false false = ok h ∧
    gate.opened.finish site.ch (.Ok h) = ok (.Insert site.ch h) ∧
    first.store_handle site.ch (channelHandle h) = ok next ∧
    h.close = sender ∧ h.id = site.id ∧ Slots.existing next site.ch = some (channelHandle h)
  slot : Rendezvous.slot next site.ch = some (site.id.val, a.handle)

private theorem install (siteOK : Ready site p target n)
    (clock : String) (sender : Std.U64)
    {a} (okRequest : process site.ctx .free false (some (input p)) (some target.view) = .ok a)
    (sid : a.session = p.session) :
    ∃ next task resume current, Installed site p target n a next task resume current clock sender := by
  obtain ⟨r, keyed, same⟩ := siteOK.source
  have passed : process site.ctx (Slots.state site) false (some (input p)) (site.found.map Target.view) = .ok a := by
    rw [siteOK.free, siteOK.found]; exact okRequest
  obtain ⟨_, first, t, q, u, h, next, pos, task, _, collect, _, _, found, started, registered,
    created, finish, close, sameId, _, put, _, slot⟩ :=
    Slots.install ⟨0, 0⟩ keyed same passed siteOK.counter clock sender
      (by intro t mem; rw [siteOK.found] at mem; cases Option.mem_def.mp mem; exact siteOK.room)
      siteOK.peerName siteOK.version (.Ok ()) false false
  cases Option.some.inj (siteOK.found.symm.trans found)
  obtain ⟨_, _, key, valid⟩ := OpenProof.registered target.valid registered
  have update : u = {target.actual with attached := u.attached} := by
    unfold entry.opening.register at registered
    repeat
      obtain ⟨_, _, registered⟩ := success.mp registered
    cases ok_injective registered
    rfl
  obtain ⟨_, row, _, call, _, appended, selected, info, _⟩ :=
    OpenProof.inserted target.actual q site.peer siteOK.counter clock sender
      siteOK.room siteOK.peerName siteOK.version
  cases ok_injective (registered.symm.trans call)
  rw [key, started.key, ← sid] at created
  rw [V2.Channels.Instance.publicId, ← RegistryIds.index siteOK.counter] at slot
  have stored : Slots.existing next site.ch = some (channelHandle h) := by
    rw [ok_injective (put.symm.trans (Slots.put first site.ch (channelHandle h)).2)]
    exact (Slots.targeted _ _ _).1
  exact ⟨next, task, pos, u, ⟨valid, update, ⟨row, appended, selected, congrArg V2.AttachmentInfo.since info⟩,
    ⟨q, first, h, started, registered, key.trans started.key, collect, created, finish, put, close, sameId, stored⟩, slot⟩⟩

def payload (bytes : Slice Std.U8) : V2.Input.UnitData :=
  ⟨bytes.val.map (fun b => UInt8.ofBitVec b.bv), none⟩

def viewer (row : entry.pages.Attachment) : gate.Updated :=
  ⟨row.id, row.last_input⟩

def marked (row : entry.pages.Attachment) (now : String) :=
  {row with last_input := some now}

structure Enqueued (c : gate.Connection) (site : Site) (p : entry.proto.message.Open)
    (bytes : Slice Std.U8) (session : input.Session) (current : entry.pages.Session) (now : String) : Prop where
  call : ∃ selected stored after,
    c.input site.ch bytes = ok (.Queue site.id selected stored none) ∧
    selected.id = p.session ∧ InputProof.data stored none = payload bytes ∧
    session.queue_input stored none = ok (.Ok (), after) ∧
    InputProof.seen after = ⟨some (Receive.path session).2, true⟩
  stamp : ∀ row, current.attached.val = [row] → row.id = site.id →
    let rows := current.attached.val.map viewer
    Receive.lookup rows site.id = ok (some (viewer row)) ∧
    gate.after_input ⟨some (viewer row)⟩ site.ch now (.Ok ()) =
      ok (none, ⟨some (viewer (marked row now))⟩)

theorem send (siteOK : Ready site p target n)
    (clock : String) (sender : Std.U64)
    (initial : p.resume = none) (bytes : Slice Std.U8) (nonempty : bytes.val ≠ [])
    (sample : gate.Session → input.Session) (now : String)
    (accept : V2.Input.UnitData → Nat → Bool)
    (sent : Receive.witness (sample ⟨p.session⟩) accept)
    {free} (active : (Receive.path (sample ⟨p.session⟩)).1 = .queue free)
    (room : V2.Input.reserve free (payload bytes).bytes.length = true)
    (accepted : accept (payload bytes) (payload bytes).bytes.length = true) :
    ∃ next task current,
      Installed site p target n (fresh (input p) target.view) next task none current clock sender ∧
      Enqueued next site p bytes (sample ⟨p.session⟩) current now := by
  let session := sample ⟨p.session⟩
  have passed := writable (r := input p) (s := target.view) siteOK.access siteOK.engine siteOK.space
    siteOK.usable siteOK.writable (by simp [input, initial])
  obtain ⟨next, task, resume, current, installed⟩ := install siteOK clock sender passed rfl
  have empty : resume = none := by
    obtain ⟨_, _, _, start, _⟩ := installed.calls
    have h := start.resume
    cases resume <;> simp [fresh] at h ⊢
  subst resume
  have allowed : V2.Access.channelWrite (Rendezvous.slot next site.ch) =
      .writable site.id.val p.session := by rw [installed.slot]; rfl
  obtain ⟨id, ⟨key⟩, stored, result, after, code, updated, route, same, nameEq, exactBytes, push, effect,
    seen, converted, _, lookup, recorded, _⟩ :=
    Receive.deliveryAttempt next site.ch bytes site.id.val p.session allowed
      sample (fun _ => current.attached.val.map viewer) now accept sent
  change key = p.session at nameEq
  subst key
  cases UScalar.eq_of_val_eq same
  have succeeds : V2.Input.enqueue (Receive.path session).1 (Receive.path session).2
      (InputProof.seen session) (payload bytes) accept = (.ok (), ⟨some (Receive.path session).2, true⟩) := by
    rw [active]
    simp only [V2.Input.enqueue, V2.Input.attempt, V2.Input.push, room, accepted]
    simp [V2.Input.note, payload, nonempty]
  unfold payload at succeeds
  rw [succeeds] at effect seen
  have success : result = .Ok () := by
    cases result with
    | Ok _ => rfl
    | Err e => rcases e with ⟨kind, reason⟩; cases kind <;> simp [InputProof.result] at effect
  refine ⟨next, task, current, installed, ⟨⟨_, _, _, route, rfl, exactBytes, success ▸ push, seen⟩, ?_⟩⟩
  intro row rows matchesId
  rw [success] at converted
  cases Option.some.inj converted
  specialize lookup (by rw [succeeds]; rfl)
  have found : Receive.selectedRow (current.attached.val.map viewer) site.id =
      ⟨some (viewer row)⟩ := by simp [rows, Receive.selectedRow, viewer, matchesId]
  rw [found] at lookup recorded
  refine ⟨lookup, ?_⟩
  have changeRow : updated = ⟨some (viewer (marked row now))⟩ := by
    simpa [gate.after_input, core.result.Result.is_ok, viewer, marked, Receive.failure] using recorded.symm
  rw [← changeRow]
  exact recorded

def request (site : Site) (p : entry.proto.message.Open) (saved : entry.proto.message.StreamCursor) :=
  {p with resume := some ⟨site.inc, saved.offset, saved.marker⟩}

def returned (p : entry.proto.message.Open) (saved : entry.proto.message.StreamCursor) :
    V2.Opening.Admission := ⟨p.session, false, some (cursor saved), .none⟩

theorem again (siteOK : Ready site p target n)
    (clock : String) (sender : Std.U64)
    (ended : target.view.running = false) (saved : entry.proto.message.StreamCursor)
    (prior : saved.marker.val ≤ target.view.latest) :
    ∃ next task current,
      Installed site (request site p saved) target n (returned p saved) next task (some saved) current clock sender := by
  have passed := offered (r := input p) (s := target.view) (cursor saved)
    siteOK.access siteOK.engine siteOK.space siteOK.usable siteOK.writable ended prior
  have ready : Ready site (request site p saved) target n := by
    exact ⟨siteOK.source, siteOK.found, siteOK.free, siteOK.access, siteOK.engine,
      siteOK.space, siteOK.usable, siteOK.writable, siteOK.counter, siteOK.room,
      siteOK.peerName, siteOK.version⟩
  obtain ⟨next, task, resume, current, installed⟩ := install ready clock sender passed rfl
  have position : resume = some saved := by
    obtain ⟨_, _, _, start, _⟩ := installed.calls
    have equal : some (cursor saved) = resume.map cursor := start.resume
    rcases saved with ⟨off, marker⟩
    rcases resume with _|⟨b, k⟩
    · contradiction
    obtain ⟨bytes, seq⟩ := V2.Cursor.mk.inj (Option.some.inj equal)
    rw [UScalar.eq_of_val_eq (i := off) (j := b) bytes,
      UScalar.eq_of_val_eq (i := marker) (j := k) seq]
  subst resume
  exact ⟨next, task, current, installed⟩

end ScopedEntry

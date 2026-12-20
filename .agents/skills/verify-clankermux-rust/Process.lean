import Offer
import Conn
import Registration
import ActivationProof

open Aeneas Aeneas.Std Result entry proto.message
open V2.Opening

namespace OpenProof

structure Target where
  actual : pages.Session
  valid : Pages.Valid actual

def Target.count (s : Target) : opening.State :=
  ⟨alloc.vec.Vec.from (List.replicate s.actual.attached.val.length ()) (by simp)⟩

def Target.running (s : Target) : Bool := (Pages.full s.actual).status == .running

def Target.view (s : Target) : V2.Opening.Session :=
  ⟨s.actual.attached.val.length, (Pages.coords s.actual.body).marker, s.running⟩

def Observed (p : Open) (running : Bool) (id : Std.U64)
    (resume : Option StreamCursor) (result : Except V2.ErrorCode V2.Opening.Admission) : Prop :=
  ∃ o a, opening.report p ⟨if running then .Ok () else .Err (), alloc.vec.Vec.new _⟩ id = ok o ∧
    result = .ok a ∧ a.session = p.session ∧ a.readOnly = p.read_only ∧
    a.resume = resume.map cursor ∧ reflects o id a.apply

def Checked (channel : Std.U32) (s : Target) (limit : opening.Limits) (inc : String) (id : Std.U64)
    (p : Open) (result : Except V2.ErrorCode V2.Opening.Admission) : Prop :=
  ∃ capacity, opening.capacity s.count limit id none = ok (capacity, some id) ∧
    match capacity with
    | .Err (code, message) => code = .LimitExceeded ∧ result = .error .limitExceeded ∧
      gate.opened.finish channel (.Err (.LimitExceeded, message)) = ok (.Error channel .LimitExceeded message)
    | .Ok _ =>
      ∃ out, opening.offer ⟨inc⟩ p s.actual = ok out ∧
        match out with
        | .Err (code, message) => code = .InvalidRequest ∧ result = .error .invalidRequest ∧
          gate.opened.finish channel (.Err (.InvalidRequest, message)) = ok (.Error channel .InvalidRequest message)
        | .Ok resume => Observed p s.running id resume result

theorem checked (channel : Std.U32) (s : Target) (limit : opening.Limits) (inc : String)
    (id : Std.U64) (p : Open) :
    Checked channel s limit inc id p (accept (input p) s.view limit.attachments.val inc) := by
  refine ⟨_, capacity _ _ _, ?_⟩
  unfold accept
  simp only [Target.view, Target.count, alloc.vec.Vec.from_val, List.length_replicate]
  by_cases full : limit.attachments.val ≤ s.actual.attached.val.length
  · simp only [full, ↓reduceIte]; exact ⟨trivial, rfl, rfl⟩
  simp only [full, ↓reduceIte]
  obtain ⟨out, call, observation⟩ := proposal s.valid inc p
  refine ⟨out, call, ?_⟩
  cases out with
  | Err e =>
    obtain ⟨code, err⟩ := observation
    rw [err]
    exact ⟨code, rfl, rfl⟩
  | Ok resume =>
    obtain ⟨o, applied, same⟩ := initial p s.running id
    rw [show candidate inc (Pages.coords s.actual.body).marker (input p).resume = .ok (resume.map cursor) from observation]
    exact ⟨o, ⟨p.session, p.read_only, resume.map cursor, effect (input p) s.running⟩,
      applied, rfl, rfl, rfl, rfl, same⟩

structure Site where
  conn : gate.Connection
  scope : _root_.Admission.small (_root_.Admission.authority conn.access).scope
  handshake : gate.proto.message.Hello
  seen : conn.hello = some handshake
  expected : String
  bound : expected.toByteArray.size ≤ Std.U32.max
  fits : ∀ e ∈ handshake.engine, e.toByteArray.size ≤ Std.U32.max
  id : Std.U64
  ch : Std.U32
  found : Option Target

def Site.hello (site : Site) := site.handshake.engine

def Site.peer (site : Site) : ClientPeer :=
  ⟨site.handshake.client.name, site.handshake.client.version⟩

def Site.inc (site : Site) := site.conn.registry.incarnation

def Site.limit (site : Site) : opening.Limits := ⟨site.conn.registry.config.limits.attachments⟩

def Site.registry (site : Site) : activation.Registry :=
  let l := site.conn.registry.config.limits
  ⟨⟨⟨l.max_frame, l.control_body, l.ring, l.input_queue, l.scrollback, l.continuation,
    l.label, l.text, l.markers, l.records, l.commands, l.page, l.hello_timeout, l.remove_grace,
    l.events, l.attachments⟩⟩⟩

def Site.ctx (site : Site) : Context :=
  ⟨_root_.Admission.authority site.conn.access, site.hello, site.expected, site.inc, site.limit.attachments.val⟩

def Verified (site : Site) (p : Open) (result : Except V2.ErrorCode V2.Opening.Admission) (issued : Bool) : Prop :=
  ∃ c, opening.Connection.validate ⟨none⟩ site.ch p ⟨site.hello⟩ (toStr site.expected site.bound)
      (lookup site.found.isSome) none = ok (c, searched (input p)) ∧
    match c.writer with
    | some (k, e) => issued = false ∧ k = site.ch ∧
      match e with
      | .InvalidRequest => result = .error .invalidRequest
      | .NoSuchSession => result = .error .noSuchSession
      | .EngineMismatch => result = .error .engineMismatch
      | _ => False
    | none => issued = true ∧ ∃ s, site.found = some s ∧ Checked site.ch s site.limit site.inc site.id p result

def Authorized (site : Site) (p : Open) (result : Except V2.ErrorCode V2.Opening.Admission) (issued : Bool) : Prop :=
  ∃ out, site.conn.open_access site.ch (gated p) = ok out ∧
    match out with
    | .Ok q => let req := {p with read_only := q.read_only}
               q = gated req ∧ Verified site req result issued
    | .Err (ch, e) => issued = false ∧ ch = site.ch ∧ result = .error (_root_.Admission.error e)

def proceed (site : Site) (p : Request) : Except V2.ErrorCode (Request × V2.Opening.Session) := do
  V2.Opening.validate p site.found.isSome site.hello site.expected
  match site.found with
  | none => throw .noSuchSession
  | some s => return (p, s.view)

def conclude (site : Site) (ready : Except V2.ErrorCode (Request × V2.Opening.Session)) := do
  let (p, s) ← ready
  accept p s site.limit.attachments.val site.inc

theorem verified (site : Site) (p : Open) :
    let ready := proceed site (input p)
    Verified site p (conclude site ready) ready.toOption.isSome := by
  intro ready
  unfold ready
  obtain ⟨c, call, action⟩ := validate p site.ch site.found.isSome site.hello site.expected
    site.bound site.fits
  refine ⟨c, call, ?_⟩
  unfold proceed
  cases d : V2.Opening.validate (input p) site.found.isSome site.hello site.expected with
  | error code =>
    rw [d] at action
    cases code <;> simp [response] at action <;> subst c <;> exact ⟨rfl, rfl, rfl⟩
  | ok _ =>
    rw [d] at action
    simp [response] at action
    subst c
    cases found : site.found with
    | none =>
      simp [V2.Opening.validate, found] at d
      split at d <;> contradiction
    | some s => exact ⟨rfl, s, rfl, checked ..⟩

theorem authorized (site : Site) (p : Open) :
    let ready := authorize site.ctx.authority (input p) >>= proceed site
    Authorized site p (conclude site ready) ready.toOption.isSome := by
  intro ready
  unfold ready
  obtain ⟨o, call, auth⟩ := permit site.conn site.ch p site.scope
  refine ⟨o, call, ?_⟩
  unfold Site.ctx
  cases o
  · obtain ⟨same, result⟩ := auth
    rw [result]
    exact ⟨same, verified ..⟩
  · obtain ⟨ch, result⟩ := auth
    rw [result]
    exact ⟨rfl, ch, rfl⟩


abbrev Decoded := core.result.Result Open String

def request : Decoded → Option Request
  | .Ok p => some (input p)
  | .Err _ => none

def Entered (site : Site) (stop : Bool) (inbox : Decoded)
    (result : Except V2.ErrorCode V2.Opening.Admission) (issued : Bool) : Prop :=
  ∃ reply accepted, opening.Connection.decode ⟨none⟩ site.ch stop inbox none = ok (⟨reply⟩, accepted) ∧
    match reply, accepted with
    | some (k, .Internal), none => issued = false ∧ k = site.ch ∧ result = .error .internal
    | some (k, .InvalidRequest), none => issued = false ∧ k = site.ch ∧ result = .error .invalidRequest
    | none, some p => Authorized site p result issued
    | _, _ => False

theorem entered (site : Site) (stop : Bool) (inbox : Decoded) (slot : Slot)
    (available : slot ≠ .occupied) :
    Entered site stop inbox (process site.ctx slot stop (request inbox) (site.found.map Target.view))
      (preflight site.ctx slot stop (request inbox) (site.found.map Target.view)).toOption.isSome := by
  obtain ⟨reply, accepted, call, detail⟩ := decoding site.ch stop inbox
  refine ⟨reply, accepted, call, ?_⟩
  simp only [process, preflight, available, ↓reduceIte, Option.isSome_map]
  cases stop <;> cases inbox <;> (simp [decode] at detail; simp only [request])
  · obtain ⟨rfl, p, rfl, eq⟩ := detail
    rw [← eq]
    have a := authorized site p
    unfold proceed at a
    cases found : site.found <;> rw [found] at a <;> exact a
  all_goals obtain ⟨rfl, rfl⟩ := detail; exact ⟨rfl, rfl, rfl⟩

theorem opening (site : Site) (h : Option gate.Handle) (sent : core.result.Result Unit Unit)
    (stop : Bool) (inbox : Decoded) :
    let result := process site.ctx (slot (h.map _root_.Admission.handle)) stop
      (request inbox) (site.found.map Target.view)
    let issued := (preflight site.ctx (slot (h.map _root_.Admission.handle)) stop
      (request inbox) (site.found.map Target.view)).toOption.isSome
    ∃ p r, prior h sent = ok p ∧ attempt.reserve site.ch p = ok r ∧
      if r.proceed then Entered site stop inbox result issued else
        r.ended = some .ChannelInUse ∧ result = .error .channelInUse ∧ issued = false := by
  obtain ⟨p, read, call⟩ := channel h site.ch sent
  refine ⟨p, _, read, call, ?_⟩
  cases slot (h.map _root_.Admission.handle)
  · exact entered site stop inbox .free (by decide)
  · cases conflict sent <;> exact ⟨rfl, rfl, rfl⟩
  · exact entered site stop inbox .join (by decide)


theorem reservation (site : Site) (h : Option gate.Handle) (sent : core.result.Result Unit Unit)
    (stop : Bool) (inbox : Decoded) {n} (claimed : RegistryIds.After n site.id) :
    let x : Attempt := ⟨site.ctx, slot (h.map _root_.Admission.handle), stop,
      request inbox, site.found.map Target.view⟩
    ∃ p r, prior h sent = ok p ∧ attempt.reserve site.ch p = ok r ∧
      match x.ticket n with
      | none =>
        if r.proceed then Entered site stop inbox x.reply false else
          r.ended = some .ChannelInUse ∧ x.reply = .error .channelInUse
      | some k =>
        r.proceed = true ∧ Entered site stop inbox x.reply true ∧
        gate.registry_ids.allocate site.id = ok site.id ∧ site.id.val = Registry.reservation k ∧
        RegistryIds.After (k+1) (site.id.wrapping_add 1#u64) := by
  intro x
  obtain ⟨p, r, before, reserve, detail⟩ := opening site h sent stop inbox
  refine ⟨p, r, before, reserve, ?_⟩
  have same : x.ticket n = if (preflight x.context x.state x.stopping x.request x.session).toOption.isSome
      then some n else none := by
    unfold Attempt.ticket
    cases preflight x.context x.state x.stopping x.request x.session <;> rfl
  rw [same]
  unfold x
  cases flag : (preflight site.ctx (slot (h.map _root_.Admission.handle)) stop (request inbox)
      (site.found.map Target.view)).toOption.isSome <;> cases proceed : r.proceed <;>
    simp [proceed, flag] at detail ⊢
  · exact detail
  · exact detail
  · exact ⟨detail, RegistryIds.step claimed⟩


def previous (site : Site) : Option gate.Handle :=
  (site.conn.channels.entries.find? (fun e => e.1 == site.ch)).map Prod.snd

theorem routed (site : Site) (header : gate.proto.frame.Header) (body raw : Slice Std.U8)
    (length : (Slice.len body).val = header.length.val)
    (routed : site.conn.route header body = ok (.Ok (.Open site.ch raw)))
    (decodeBody : Slice Std.U8 → Decoded) (sent : core.result.Result Unit Unit) (stop : Bool) :
    let h := previous site
    let inbox := decodeBody body
    let x : Attempt := ⟨site.ctx, slot (h.map _root_.Admission.handle), stop,
      request inbox, site.found.map Target.view⟩
    let used := (preflight x.context x.state x.stopping x.request x.session).toOption.isSome
    raw = body ∧
    V2.Connection.route (Rendezvous.stage site.conn) (Rendezvous.header header)
      site.conn.registry.config.limits.control_body.val = .attach .open site.ch.bv ∧
    site.conn.hello = some site.handshake ∧
    site.ctx.engine = site.handshake.engine ∧ site.peer.name = site.handshake.client.name ∧
    site.peer.version = site.handshake.client.version ∧ site.ctx.incarnation = site.conn.registry.incarnation ∧
    site.ctx.limit = site.conn.registry.config.limits.attachments.val ∧
    ∃ p r, prior h sent = ok p ∧ attempt.reserve site.ch p = ok r ∧
      if r.proceed then Entered site stop (decodeBody raw) x.reply used
      else r.ended = some .ChannelInUse ∧ x.reply = .error .channelInUse ∧ used = false := by
  intro h inbox x used
  obtain ⟨out, call, exactBody, branch⟩ := Rendezvous.receive site.conn header body length
  have eq := ok_injective (call.symm.trans routed)
  subst out
  have same : raw = body := exactBody
  subst raw
  refine ⟨rfl, branch.symm, site.seen, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact opening site h sent stop inbox

end OpenProof

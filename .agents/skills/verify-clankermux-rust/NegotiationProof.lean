import V2.Reopening
import GreetingProof
import Process
import CliLinkProof

open Aeneas Aeneas.Std Result
open V2.Client.Reopening

namespace NegotiationProof

abbrev Welcome := client_step.proto.message.Welcome

def view (w : Welcome) : V2.Connection.Welcome :=
  let l := w.limits
  ⟨w.version.val, ⟨w.server.name, w.server.version⟩, w.engine, w.incarnation, w.capabilities.val,
    ⟨l.max_frame.val, l.control_body.val, l.ring.val, l.input_queue.val, l.scrollback.val,
     l.continuation.val, l.label.val, l.text.val, l.markers.val, l.records.val, l.commands.val,
     l.page.val, l.hello_timeout.val, l.remove_grace.val, l.events.val, l.attachments.val⟩⟩

def frame (kind : V2.FrameKind) (body : V2.WireBytes) : V2.Header :=
  ⟨kind,0,BitVec.ofNat 32 body.length⟩

def buffered (kind : V2.FrameKind) (body : V2.WireBytes) := V2.encodeHeader (frame kind body) ++ body

private theorem poll (p : greeting.Parser) (kind : V2.FrameKind) (body : V2.WireBytes)
    (small : body.length ≤ V2.Limits.defaults.maxFrame) :
    ∃ d rest r, Decode.Related d (buffered kind body) ∧ greeting.poll d p = ok (r,rest) ∧
      Decode.Related rest [] ∧ GreetingProof.read r = some
        (V2.Client.Greeting.first p.welcome p.error (.frame (frame kind body) body)) := by
  let h := frame kind body
  have len : h.length.toNat = body.length := by
    change body.length ≤ 1048576 at small
    simp [h, frame]; omega
  have size : (buffered kind body).length = 10 + body.length := by
    simp [buffered,V2.headerLength,V2.headerLen]
  let d : greeting.Decoder := ⟨alloc.vec.Vec.from
    ((buffered kind body).map fun b => (⟨b⟩ : Std.U8)) (by
      change body.length ≤ 1048576 at small
      simp only [List.length_map,size]; scalar_tac), 0#usize⟩
  have ready : Decode.Related d (buffered kind body) := by
    refine ⟨_,⟨Nat.zero_le _,rfl⟩,?_⟩
    simp [unread, d, List.map_map, Function.comp_def]
  have le : h.length.toNat ≤ V2.Limits.defaults.maxFrame := len ▸ small
  have fits : Decode.FitsPoll d.pos.val (buffered kind body) V2.Limits.defaults.maxFrame := by
    refine ⟨by change UScalar.inBounds .Usize (0 + 10); scalar_tac,?_⟩
    unfold buffered
    rw [V2.headerRoundTrip, ite_eq_right (Nat.not_lt_of_ge le)]
    change UScalar.inBounds .Usize (0 + 10 + h.length.toNat)
    change body.length ≤ 1048576 at small
    rw [len]; scalar_tac
  obtain ⟨complete,left⟩ := V2.Decoder.complete h body [] _ le len
  rw [List.append_nil] at complete left
  obtain ⟨r,rest,call,read,_,consumed⟩ := GreetingProof.poll d _ p ready fits
  unfold buffered at read consumed
  rw [complete] at read consumed
  rw [left] at consumed
  exact ⟨d,rest,r,ready,call,consumed,read⟩

theorem refused (p : greeting.Parser) (body : V2.WireBytes)
    (small : body.length ≤ V2.Limits.defaults.maxFrame) (msg : String)
    (typed : p.error body = .ok ⟨none,.VersionMismatch,msg⟩)
    (shell : cli_link.Shell) (ws : Option cli_link.Dimensions) :
    let failure := cli_link.Error.Server ⟨none,.VersionMismatch,msg⟩
    ∃ d rest, Decode.Related d (buffered .error body) ∧
      greeting.poll d p = ok (.Err (.Server ⟨none,.VersionMismatch,msg⟩),rest) ∧
      cli_link.retry (.Err failure) = ok (some (.Err failure)) ∧
      cli_link.next (.Refused failure) shell ws = ok (.Failed failure,shell) := by
  obtain ⟨d,rest,r,ready,call,_,read⟩ := poll p .error body small
  refine ⟨d,rest,ready,?_,rfl,CliLinkProof.refused ..⟩
  cases r with
  | Ok => simp [GreetingProof.read,V2.Client.Greeting.first,frame,typed] at read
  | Err e =>
    cases e <;> simp [GreetingProof.read,V2.Client.Greeting.first,frame,typed] at read
    exact read ▸ call

variable {H : Type} (handler : client_step.Handler H) (defaultH : core.default.Default H)

theorem unrelated (s : client_step.Attachment H) (x : client_step.Login) (auto : Bool)
    (w : Welcome) (ids : alloc.vec.Vec String)
    (same : "active-size" ∈ ids.val ↔ "active-size" ∈ w.capabilities.val) :
    client_step.login handler defaultH auto x s ⟨{w with capabilities := ids}⟩ =
      client_step.login handler defaultH auto x s ⟨w⟩ := by
  obtain ⟨n,first,cap,_⟩ := Handshake.submitted handler defaultH auto x s ⟨w⟩
  obtain ⟨m,second,bound,_⟩ := Handshake.submitted handler defaultH auto x s ⟨{w with capabilities := ids}⟩
  have eq : m = n := UScalar.eq_of_val_eq (bound.trans cap.symm)
  rw [first,second,eq]
  by_cases active : "active-size" ∈ w.capabilities.val <;>
    simp [Handshake.cli,Handshake.negotiated,V2.Client.CliLink.advertised,same,active,Handshake.put]

def bodyOf (w : V2.Connection.Welcome) := Rendezvous.Example.utf8 (V2.Payload.welcomeObject w)

theorem exchange (c : gate.Connection) (waiting : c.hello = none) (empty : c.channels.entries = [])
    (scope : Admission.small (Admission.authority c.access).scope)
    (sent : gate.proto.message.Hello) (version : sent.version.val = V2.protocolVersion)
    (fits : ∀ e ∈ sent.engine, e.toByteArray.size ≤ Std.U32.max)
    (engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (p : greeting.Parser) (w : Welcome)
    (same : view w = V2.Connection.welcome (Admission.authority c.access) (Rendezvous.server c engine))
    (typed : p.welcome (bodyOf (view w)) = .ok w)
    (small : (bodyOf (view w)).length ≤ V2.Limits.defaults.maxFrame)
    (s : client_step.Attachment H) (x : client_step.Login)
    (id : Std.U64) (found : Option OpenProof.Target) :
    let site : OpenProof.Site := ⟨{c with hello := some sent},scope,sent,rfl,engine,bound,fits,id,1#u32,found⟩
    let request := Handshake.input true w x s
    let target := found.map OpenProof.Target.view
    let proposed := OpenProof.input request
    ∃ issued d rest n,
      Rendezvous.stage c = .awaiting ∧ OpenProof.previous site = none ∧
      gate.Connection.impl.hello c (Rendezvous.rawInput
        (some (V2.Payload.helloObject (Rendezvous.hello sent)))) (.Ok sent) (toStr engine bound) =
        ok (.Ok (.Welcome,0#u32,issued),site.conn) ∧
      Rendezvous.project issued = view w ∧
      Decode.Related d (buffered .welcome (bodyOf (Rendezvous.project issued))) ∧
      greeting.poll d p = ok (.Ok (some w),rest) ∧ Decode.Related rest [] ∧
      ("session-scoped" ∈ w.capabilities.val ↔ (Admission.authority c.access).scope.isSome) ∧
      "active-size" ∈ w.capabilities.val ∧
      client_step.again handler defaultH x s ⟨w⟩ =
        ok ((1#u32,Handshake.cli true w x s),Handshake.put s w n) ∧
      n.val = V2.cap c.registry.config.limits.continuation.val Std.Usize.max ∧
      request.viewport = none ∧ request.profile = none ∧ request.resume = (Handshake.live s).map Handshake.send ∧
      OpenProof.Entered site false (.Ok request) (automatic site.ctx proposed target)
        (V2.Opening.preflight site.ctx .free false (some proposed) target).toOption.isSome := by
  intro site request target proposed
  obtain ⟨issued,hello,projected⟩ := (Rendezvous.welcome c sent version engine bound scope).2
  have delivered := projected.trans same.symm
  obtain ⟨d,rest,r,ready,call,clear,read⟩ := poll p .welcome _ small
  have accepted : greeting.poll d p = ok (.Ok (some w),rest) := by
    rw [(V2.Client.Greeting.accepts ..).2 ⟨rfl,typed⟩] at read
    cases r with
    | Ok => simp [GreetingProof.read] at read; exact read ▸ call
    | Err e => cases e <;> simp [GreetingProof.read] at read
  have caps := congrArg V2.Connection.Welcome.capabilities same
  change w.capabilities.val = _ at caps
  have active : "active-size" ∈ w.capabilities.val := by
    rw [caps]; simp [V2.Connection.welcome]; split <;> simp
  obtain ⟨n,opened,cap,_⟩ := Handshake.submitted handler defaultH true x s ⟨w⟩
  have limit : w.limits.continuation.val = c.registry.config.limits.continuation.val :=
    congrArg (fun u => u.limits.continuation) same
  obtain ⟨_,_,profile,resume,size⟩ := Handshake.wire true w x s
  have omitted : request.viewport = none := by
    simpa [Handshake.negotiated,V2.Client.CliLink.advertised,active,V2.Client.CliLink.offerSize] using size
  refine ⟨issued,d,rest,n,by simp [Rendezvous.stage,waiting],
    by simp [OpenProof.previous,site,empty],hello,delivered,by rw [delivered];exact ready,
    accepted,clear,by rw [caps]; exact V2.Connection.scopeAdvertised ..,active,opened,
    cap.trans (congrArg (fun z => V2.cap z Std.Usize.max) limit),omitted,profile,resume,?_⟩
  have noSize : proposed.viewport = none := by simp [proposed,OpenProof.input,omitted]
  rw [← decision site.ctx proposed noSize]
  exact OpenProof.entered site false (.Ok request) .free (by decide)

end NegotiationProof

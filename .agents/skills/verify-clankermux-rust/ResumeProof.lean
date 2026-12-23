import V2.Reopening
import Begin
import CliLinkProof

open Aeneas Aeneas.Std Result client_step
open V2.Client.CliLink (retry offerSize)

namespace ResumeProof

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def received (wire : departure.Connection) : Connection :=
  let w := wire.welcome
  let l := w.limits
  ⟨⟨w.version,w.server,w.engine,w.incarnation,w.capabilities,
    ⟨l.max_frame,l.control_body,l.ring,l.input_queue,l.scrollback,l.continuation,l.label,l.text,
     l.markers,l.records,l.commands,l.page,l.hello_timeout,l.remove_grace,l.events,l.attachments⟩⟩⟩

def Offered (x : Login) (s : Attachment H) (wire : departure.Connection)
    (resume : Option proto.message.Resume) : Prop :=
  let conn := received wire
  let viewport := if offerSize true (Handshake.negotiated conn.welcome) x.opts.read_only then some x.outer else none
  let request : proto.message.Open := ⟨x.opts.session,x.opts.read_only,viewport,none,resume⟩
  ∃ n, again h d x s conn = ok ((1#u32,request),Handshake.put s conn.welcome n) ∧
    (V2.Client.Outgoing.register (wire.env.atLock.map UScalar.val) (wire.env.occupied 1#u32) = .claim →
      ∃ r, wire.open 1#u32 request = ok (r,Outgoing.after wire (Outgoing.openTrace wire 1#u32 request)) ∧
        (r = .Ok wire.env.inbox ↔ wire.env.sent (Outgoing.opened wire 1#u32 request) = none))

private theorem offer (x : Login) (s : Attachment H) (wire : departure.Connection) :
    Offered h d x s wire (Handshake.live s) := by
  obtain ⟨n,call,_⟩ := Handshake.submitted h d true x s (received wire)
  exact ⟨n,call,Outgoing.claimed wire _ _⟩

theorem linkLoss (s : Attachment H)
    (shell : cli_link.Shell) (ws : Option cli_link.Dimensions) (error : Option cli_link.Error)
    (recover : retry (error.map CliLinkProof.failure) = true) (x : Login) (wire : departure.Connection) :
    cli_link.next (.Lost error) shell ws = ok (.Down,CliLinkProof.offline shell) ∧
    Offered h d x s wire (if Handshake.state s.state = .live then some s.cursor else none) := by
  refine ⟨(CliLinkProof.reconnects shell ws error).mpr recover,?_⟩
  cases mode : s.state <;> simpa [Handshake.live,Handshake.state,mode] using offer h d x s wire

def Fresh (x : Login) (wire : departure.Connection) : Prop :=
  ∃ fresh, Attachment.new h d = ok fresh ∧ fresh.state = .Opening ∧ fresh.session = none ∧
    Offered h d x fresh wire none

private theorem reset (x : Login) (wire : departure.Connection) : Fresh h d x wire := by
  obtain ⟨fresh,new,opening,blank,_⟩ := Handshake.initial h d
  refine ⟨fresh,new,opening,blank,?_⟩
  simpa [Handshake.live,opening] using offer h d x fresh wire

theorem wrongOffset (s : Attachment H) (term : Terminal H) (live : s.state = .Streaming term)
    (f : Frame) (p : Decode) (tag : f.header.frame_type = .Output)
    (off : BitVec 64) (payload : V2.WireBytes)
    (wire : V2.parseOutput (f.payload.val.map U8.bv) = some (off,payload))
    (bad : off.toNat ≠ s.cursor.offset.val) (shell : Shell) (x : Login) (next : departure.Connection) :
    V2.Client.Reopening.allowed (NativeReceive.position s) off.toNat (payload.map UInt8.ofBitVec)
      [.disconnect,.connect,.openChannel none] ∧
    (∃ text, s.dispatch_held h d f [] p = ok (.Err (.Desync text),s,[]) ∧
      following shell (.Err (.Desync text)) none = ok (.Fresh,{shell with reopen := false})) ∧
    Fresh h d x next := by
  obtain ⟨r,read,same⟩ := parseOutputV2 f.payload.slice
  change r.map outputView = V2.parseOutput (f.payload.val.map U8.bv) at same
  rw [wire] at same
  rcases r with _ | ⟨n,bytes⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  have mismatch : n ≠ s.cursor.offset := fun eq => bad (congrArg UScalar.val eq)
  have rejected := NativeReceive.offset h d s f p [] tag n bytes read mismatch
  refine ⟨?_,⟨_,NativeReceive.pass h d s s term live f (.inl tag) [] [] p _ rejected,?_⟩,reset h d x next⟩
  · exact (V2.Client.Reopening.wrongOffset ..).mpr ⟨bad,.inr rfl⟩
  · simp [following]

theorem tooSlow (s : Attachment H) (f : Frame) (p : Decode)
    (tag : f.header.frame_type = .Error) (id : Option Std.I64) (text : String)
    (parsed : p.error f.payload = .ok (id,.TooSlow,text)) (shell : Shell)
    (x : Login) (wire : departure.Connection) :
    ClientReply.step h d s f p shell =
      ok (ClientReply.ending s,[(.Ended ⟨id,.TooSlow,text⟩,ClientReply.retain s.state,s.session)],
        .Fresh,{shell with reopen := false}) ∧ Fresh h d x wire := by
  exact ⟨ClientReply.applied h d s f p tag .TooSlow id text parsed shell,reset h d x wire⟩

end ResumeProof

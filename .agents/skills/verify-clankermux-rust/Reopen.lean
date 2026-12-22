import Handshake
import HeldRun

open Aeneas Aeneas.Std Result client_step
open V2.Client.Handshake (reopen)
open client_step.proto.message (Welcome)
open entry.stream entry.reconnect

namespace Handshake

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def accepted (answer : core.result.Result (Option entry.proto.message.StreamCursor)
    (entry.proto.message.ErrorCode × String)) : Except V2.ErrorCode (Option V2.Cursor) :=
  match answer with
  | .Ok r => .ok (r.map fun x => ⟨x.offset.val,x.marker.val⟩)
  | .Err _ => .error .invalidRequest

theorem gate (s : Attachment H) (w : Welcome) (request : entry.proto.message.Open)
    {stream c l xs ms} (reachable : Reachable c l xs ms stream)
    (fits : UScalar.inBounds .U64 xs.length) :
    ∃ n candidate result,
      s.open h d w = ok (candidate,put s w n) ∧
      n.val = V2.cap w.limits.continuation.val Std.Usize.max ∧
      entry.reconnect.open ⟨w.incarnation⟩ {request with resume := candidate.map send} ⟨⟨stream⟩⟩ =
        ok result ∧ accepted result = reopen (state s.state) (saved s.cursor) w.incarnation ms.length ∧
      (∀ e, result = .Err e → e.1 = .InvalidRequest) := by
  obtain ⟨n,opened,value,old⟩ := welcome h d s w
  obtain ⟨msg,gate⟩ :=
    Reconnect.openGate reachable fits w.incarnation {request with resume := (live s).map send}
  refine ⟨n,_,_,opened,value,gate,?_⟩
  rw [reopen,← old]
  cases live s with
  | none => simp [accepted,V2.Opening.candidate]
  | some a =>
    by_cases eq : a.incarnation = w.incarnation
    · by_cases future : a.marker.val ≤ ms.length <;>
        simp [accepted,send,saved,V2.Opening.candidate,eq,future]
    · simp [accepted,send,saved,V2.Opening.candidate,eq]

theorem retention (s : Attachment H) (w : Welcome) (request : entry.proto.message.Open)
    (t : Terminal H) (term : s.state = .Streaming t)
    (current : w.incarnation = s.cursor.incarnation)
    {before c l xs ms after ys ns} (initial : Reachable c l xs ms before)
    (ready : Ready c l xs ms s.cursor.offset.val s.cursor.marker.val)
    (writes : Reconnect.Grows before xs ms after ys ns) (fits : UScalar.inBounds .U64 ys.length)
    (cut : Nat) (maxFrame : Std.Usize) (channel : Std.U32) :
    let cursor : entry.proto.message.StreamCursor := ⟨s.cursor.offset,s.cursor.marker⟩
    let task : entry.Task := ⟨cursor,maxFrame,channel⟩
    let stream := withSplit after cut
    ∃ n stop yes,
      s.open h d w = ok (some s.cursor,put s w n) ∧
      entry.reconnect.open ⟨w.incarnation⟩ {request with resume := some (send s.cursor)} ⟨⟨after⟩⟩ =
        ok (.Ok (some cursor)) ∧
      stream.offset = ok stop ∧ resume_session ⟨stream⟩ cursor = ok yes ∧
      Task.gap task ⟨stream⟩ = ok (if yes then Pull.Continue else Pull.Gap) ∧
      (yes = true ↔ Ready c l ys ns s.cursor.offset.val s.cursor.marker.val) := by
  obtain ⟨n,opened,_,_⟩ := welcome h d s w
  obtain ⟨stop,yes,now,pos,allowed,gap,_,equiv⟩ :=
    Reconnect.afterWrites initial cut ⟨⟨s.cursor.offset,s.cursor.marker⟩,maxFrame,channel⟩ ready writes fits
  obtain ⟨_,admit⟩ :=
    Reconnect.openGate now fits w.incarnation {request with resume := some (send s.cursor)}
  have bound := (Reconnect.growth initial ready writes).2
  refine ⟨n,stop,yes,?_,?_,pos,allowed,gap,equiv⟩
  · simpa [live,term] using opened
  · simpa [send,current,bound.valid] using admit

theorem afterHeld (s final : Attachment H) (w : Welcome) (t : Terminal H)
    (seen calls : NativeReceive.Log H) (qs : List V2.Client.Attempt)
    (out : NativeReceive.Reflects s final seen calls (V2.Client.play (NativeReceive.start s t) qs)) :
    let plan := V2.Client.play (NativeReceive.start s t) qs
    ∃ n, final.open h d w =
      ok ((if plan.ended then none else some final.cursor),put final w n) ∧
      (saved final.cursor).cursor = plan.cursor ∧ final.cursor.incarnation = s.cursor.incarnation := by
  obtain ⟨n,opened,_,_⟩ := welcome h d final w
  refine ⟨n,?_,out.now,out.key⟩
  have known := out.active
  cases state : final.state <;> simp [NativeReceive.phase,state] at known
  · simpa [live,state,known] using opened
  · rename_i old
    cases old <;> simp at known
    simpa [live,state,← known] using opened

theorem discarded (s : Attachment H) (f : Frame) (decode : Decode) (w : Welcome)
    (tag : f.header.frame_type = .Gap) (first last : Std.U64)
    (parsed : decode.gap f.payload = .ok (first,last)) :
    ∃ next n, s.handle h d f [] decode =
      ok (.Ok (),next,[(.Gap ⟨first,last⟩,none,s.session)]) ∧
      next.cursor = s.cursor ∧ next.open h d w = ok (none,put next w n) := by
  obtain ⟨n,opened,_,_⟩ := welcome h d {s with state := .Opening} w
  exact ⟨_,n,ClientReply.gap h d s f decode tag first last parsed,rfl,opened⟩

theorem terminal (s : Attachment H) (f : Frame) (decode : Decode) (w : Welcome)
    (tag : f.header.frame_type = .Closed) (kind : delivery.proto.message.ClosedReason)
    (text : Option String) (parsed : decode.closed f.payload = .ok (kind,text)) :
    ∃ next n calls, s.handle h d f [] decode = ok (.Ok (),next,calls) ∧
      next.ended h d = ok true ∧ next.open h d w = ok (none,put next w n) := by
  obtain ⟨n,opened,_,_⟩ := welcome h d (ClientReply.ending s) w
  exact ⟨_,n,_,ClientReply.closed h d s f decode tag kind text parsed,
    (offered h d (ClientReply.ending s)).2.1,opened⟩

theorem keep (s : Attachment H) (f : Frame) (decode : Decode) (w : Welcome)
    (tag : f.header.frame_type = .Error) (k : gate.proto.message.ErrorCode) (id : Option Std.I64)
    (text : String) (parsed : decode.error f.payload = .ok (id,k,text)) :
    let allowed := (Admission.error k).keepsAttachment
    ∃ next n calls, s.handle h d f [] decode = ok (.Ok (),next,calls) ∧
      next.open h d w = ok ((if allowed then live s else none),put next w n) := by
  let next := if (Admission.error k).keepsAttachment then s else ClientReply.ending s
  obtain ⟨n,opened,_,_⟩ := welcome h d next w
  refine ⟨next,n,_,ClientReply.refusal h d s f decode tag k id text parsed,?_⟩
  cases allowed : (Admission.error k).keepsAttachment <;>
    simpa [next,allowed,live,ClientReply.ending] using opened

def viewport (s : client_step.proto.message.Size) : entry.proto.message.Size :=
  ⟨s.cols,s.rows,s.cell_width,s.cell_height⟩

open V2.Client.CliLink (offerSize)

def cli (auto : Bool) (w : Welcome) (x : Login) (a : Attachment H) : client_step.proto.message.Open :=
  ⟨x.opts.session,x.opts.read_only,if offerSize auto (negotiated w) x.opts.read_only then some x.outer else none,none,live a⟩

def input (auto : Bool) (w : Welcome) (x : Login) (a : Attachment H) : entry.proto.message.Open :=
  ⟨x.opts.session,x.opts.read_only,(cli auto w x a).viewport.map viewport,none,(cli auto w x a).resume.map send⟩

theorem submitted (auto : Bool) (x : Login) (s : Attachment H) (conn : Connection) :
    ∃ n, login h d auto x s conn = ok ((1#u32,cli auto conn.welcome x s),put s conn.welcome n) ∧
      n.val = V2.cap conn.welcome.limits.continuation.val Std.Usize.max ∧
      (cli auto conn.welcome x s).session = x.opts.session ∧ (cli auto conn.welcome x s).read_only = x.opts.read_only ∧
      (cli auto conn.welcome x s).profile = none ∧ (cli auto conn.welcome x s).resume = live s ∧
      (cli auto conn.welcome x s).viewport = (if offerSize auto (negotiated conn.welcome) x.opts.read_only then some x.outer else none) := by
  obtain ⟨n,call,cap,_⟩ := welcome h d s conn.welcome
  refine ⟨n,?_,cap,rfl,rfl,rfl,rfl,rfl⟩
  cases auto <;> cases mode : x.opts.read_only <;>
    simp [login,advertisedSize,offerSize,call,CHANNEL,cli,Connection.offer,mode,client_step.core.bool.Bool.then_some,
      alloc.string.String.Insts.CoreCloneClone.clone]
  split <;> simp

theorem recovery (plan : V2.Client.Replay) (r : NativeReceive.Reply)
    (result : NativeReceive.same r plan) (failed : plan.failure ≠ none)
    (shell : Shell) (outcome : Option Outcome) (x : Login) (conn : Connection) :
    if plan.failure = some (.turn .desync) then
      following shell r outcome = ok (.Fresh,{shell with reopen := false}) ∧
      ∃ fresh n, Attachment.new h d = ok fresh ∧
        login h d true x fresh conn = ok ((1#u32,cli true conn.welcome x fresh),put fresh conn.welcome n) ∧
        (cli true conn.welcome x fresh).resume = none
    else
      ∃ why, r = .Err (.Protocol why) ∧
        following shell r outcome = ok (.Failed (.Protocol why),shell) := by
  split
  · next desync =>
    obtain ⟨why,rfl⟩ := result.2.mpr desync
    obtain ⟨fresh,new,opening,_⟩ := initial h d
    obtain ⟨n,open_,_⟩ := submitted h d true x fresh conn
    exact ⟨by simp [following],fresh,n,new,open_,by simp [cli,live,opening]⟩
  · next other =>
    cases r with
    | Ok _ => exact (failed (result.1.mp rfl)).elim
    | Err e =>
      cases e with
      | Desync why => exact (other (result.2.mp ⟨why,rfl⟩)).elim
      | Protocol why => exact ⟨why,rfl,by simp [following]⟩

theorem wire (auto : Bool) (w : Welcome) (x : Login) (s : Attachment H) :
    let r := input auto w x s
    r.session = (cli auto w x s).session ∧ r.read_only = (cli auto w x s).read_only ∧
    r.profile = none ∧ r.resume = (live s).map send ∧
    r.viewport = (if offerSize auto (negotiated w) x.opts.read_only then
      some ⟨x.outer.cols,x.outer.rows,x.outer.cell_width,x.outer.cell_height⟩ else none) := by
  cases mode : offerSize auto (negotiated w) x.opts.read_only <;> simp [input,viewport,cli,mode]

theorem linked (auto : Bool) (x : Login) (s : Attachment H) (conn : Connection)
    {stream c l xs ms} (reachable : Reachable c l xs ms stream)
    (fits : UScalar.inBounds .U64 xs.length) :
    ∃ n result,
      login h d auto x s conn = ok ((1#u32,cli auto conn.welcome x s),put s conn.welcome n) ∧
      entry.reconnect.open ⟨conn.welcome.incarnation⟩ (input auto conn.welcome x s) ⟨⟨stream⟩⟩ =
        ok result ∧
      accepted result = reopen (state s.state) (saved s.cursor) conn.welcome.incarnation ms.length ∧
      (∀ e, result = .Err e → e.1 = .InvalidRequest) := by
  obtain ⟨n,login,_⟩ := submitted h d auto x s conn
  obtain ⟨m,choice,result,open_,_,server,refined,code⟩ :=
    gate h d s conn.welcome (input auto conn.welcome x s) reachable fits
  obtain ⟨_,same,_⟩ := welcome h d s conn.welcome
  rw [same] at open_
  have chosen : live s = choice := by simp at open_; exact open_.1
  rw [← chosen] at server
  exact ⟨n,result,login,server,refined,code⟩

end Handshake

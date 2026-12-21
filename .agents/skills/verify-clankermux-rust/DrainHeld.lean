import ClientTurn

open Aeneas Aeneas.Std Result client_step
open ClientReply (visible)
open V2.Client (Attempt Replay accept)
open V2 (StreamEvent)

namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)
abbrev Log (H : Type) := Calls Action (Terminal H)
abbrev Reply := core.result.Result Unit client_step.Error

@[local simp] private theorem ordinaryLoan (T : Type) : @Loan.mutable T ordinary = false := rfl
attribute [local simp] client_step.core.result.Result.Insts.CoreOpsTry.branch borrow
  Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

def tagged (f : Frame) := f.header.frame_type = .Output ∨
  f.header.frame_type = .Resized ∨ f.header.frame_type = .Exited

theorem pass (s after : Attachment H) (t : Terminal H) (has : s.state = .Streaming t)
    (f : Frame) (tag : tagged f) (seen calls : Log H) (p : Decode) (r : Reply)
    (stream : s.stream h d f seen p = ok (r,after,calls)) :
    s.dispatch_held h d f seen p = ok (r,after,calls) := by
  rw [Attachment.dispatch_held]
  rcases tag with tag|tag|tag <;> cases r <;> simp [tag,has,stream]

theorem inactive (s : Attachment H) (ended : phase s.state = some true) (f : Frame)
    (tag : tagged f) (seen : Log H) (p : Decode) :
    s.dispatch_held h d f seen p = ok (.Err (.Protocol ""),s,seen) := by
  rw [Attachment.dispatch_held]
  cases mode : s.state <;> simp [phase,mode] at ended
  rcases tag with tag|tag|tag <;> simp [tag,core.fmt.rt.Argument.new_debug,core.fmt.Arguments.new,
    alloc.fmt.format,core.hint.must_use,core.fmt.rt.Argument,core.fmt.Arguments]

def event (f : Frame) (p : Decode) : Option StreamEvent :=
  match f.header.frame_type with
  | .Output => (V2.parseOutput (f.payload.val.map U8.bv)).map fun (off,data) =>
    .output off.toNat (data.map UInt8.ofBitVec)
  | .Resized => (p.resized f.payload).toOption.map fun (seq,off,c,r) =>
    .marker ⟨seq.val,off.val,.resized c.val r.val⟩
  | .Exited => (p.exited f.payload).toOption.map fun (seq,off,e) =>
    .marker ⟨seq.val,off.val,.exited (StreamProof.exit e)⟩
  | _ => none

def reply (t : Terminal H) (f : Frame) (p : Decode) :=
  match f.header.frame_type with
  | .Resized =>
    match p.resized f.payload with
    | .ok (_,_,c,r) => (t.size t.value c r 0#u32 0#u32).1
    | _ => true
  | _ => true

def room (f : Frame) (p : Decode) :=
  match event f p with
  | some (.output off data) => off + data.length ≤ Std.U64.max
  | _ => True

theorem decoded (s : Attachment H) (f : Frame) (seen : Log H) (p : Decode) (t : Terminal H)
    (state : s.state = .Streaming t) (tag : tagged f) (space : room f p)
    (count : s.cursor.marker.val < Std.U64.max) :
    match event f p with
    | some e => Fired h d s f p seen e (reply t f p)
    | none => ∃ msg, s.stream h d f seen p = ok (.Err (.Protocol msg),s,seen) := by
  rcases tag with tag|tag|tag
  · cases wire : V2.parseOutput (f.payload.val.map U8.bv) with
    | none => simp [event,tag,wire];exact ⟨_,short h d s f p seen tag wire⟩
    | some value =>
      rcases value with ⟨off,bytes⟩
      simp [event,reply,room,tag,wire] at space ⊢
      exact outputTurn h d s f p seen tag off bytes wire space
  · cases read : p.resized f.payload with
    | error msg =>
      simp [event,tag,read]; exact ⟨_,malformed h d s f p seen msg (.inl ⟨tag,read⟩)⟩
    | ok value =>
      rcases value with ⟨seq,off,c,r⟩
      simp [event,tag,read,reply]
      exact resizeTurn h d s f p seen tag seq off c r read count t state
  · cases read : p.exited f.payload with
    | error msg =>
      simp [event,tag,read];exact ⟨_,malformed h d s f p seen msg (.inr ⟨tag,read⟩)⟩
    | ok value =>
      rcases value with ⟨seq,off,e⟩
      simp [event,tag,read,reply]
      exact exitTurn h d s f p seen tag seq off e read count t state

inductive Sent (base : Log H) (session : Option client.proto.message.Session) :
    List StreamEvent → Log H → Prop
  | start : Sent base session [] base
  | push {events calls e action} (t : Terminal H) (prior : Sent base session events calls)
      (fired : Agrees e action) :
      Sent base session (events ++ [e]) (calls ++ [(action,some t,session)])

structure Reflects (start s : Attachment H) (base seen : Log H) (m : Replay) : Prop where
  now : position s = m.cursor
  active : phase s.state = some m.ended
  work : operations s = m.work
  key : s.cursor.incarnation = start.cursor.incarnation
  session : s.session = start.session
  events : Sent base start.session m.fired seen

def same (r : Reply) (s : Replay) :=
  (r = .Ok () ↔ s.failure = none) ∧
  ((∃ reason, r = .Err (.Desync reason)) ↔ s.failure = some (.turn .desync))

def Step (beginning s : Attachment H) (base seen : Log H) (m : Replay) (f : Frame) (p : Decode)
    (a : Attempt) := ∃ r next called,
    s.dispatch_held h d f seen p = ok (r,next,called) ∧
    Reflects beginning next base called (m.next a) ∧ same r (m.next a)

theorem reflects (beginning s : Attachment H) (base seen : Log H) (m : Replay)
    (f : Frame) (p : Decode) (t : Terminal H) (e : StreamEvent) (resize : Bool)
    (has : s.state = .Streaming t) (current : Reflects beginning s base seen m)
    (open_ : m.failure = none) (tag : tagged f)
    (fired : Fired h d s f p seen e resize) :
    Step h d beginning s base seen m f p ⟨some e,resize⟩ := by
  obtain ⟨r,next,called,run,cursor,verdict,logged,key,session,phaseAfter,calls⟩ := fired
  have active : m.ended = false := by simpa [has,phase] using current.active.symm
  have was : phase s.state = some false := by simp [has,phase]
  have currentTerm : visible s.state = some t := by simp [has,visible]
  simp only [currentTerm,Option.isSome_some,current.now] at cursor verdict logged calls
  specialize phaseAfter was
  simp only [has,visible,Option.isSome_some,current.now] at phaseAfter
  refine ⟨r,next,called,pass h d s next t has f tag seen called p r run,?_,?_⟩
  · refine ⟨?_,?_,?_,key.trans current.key,session.trans current.session,?_⟩
    · simpa [Replay.next,open_,active] using cursor
    · simpa [Replay.next,open_,active] using phaseAfter
    · simpa [Replay.next,open_,active,current.work] using logged
    · simp [Replay.next,open_,active]
      split
      · next ok =>
        rw [ite_eq_left ok] at calls
        obtain ⟨action,eq,payload⟩ := calls
        rw [eq,current.session]
        obtain ⟨shown,present⟩ : ∃ u, visible next.state = some u := by
          cases view : next.state <;> simp [phase,view,visible] at phaseAfter ⊢
          rename_i old
          cases old <;> simp_all [phase,ClientReply.retain]
        rw [present]
        exact .push shown current.events payload.1
      · next bad =>
        rw [ite_eq_right bad] at calls
        rw [calls]
        exact current.events
  · simp [same,Replay.next,open_,active,←verdict]
    cases r with
    | Ok _ => simp [status]
    | Err error => cases error <;> simp [status,has,visible]

def item (s : Attachment H) (f : Frame) (p : Decode) : Attempt :=
  ⟨event f p,match s.state with | .Streaming t => reply t f p | _ => true⟩

theorem one (beginning s : Attachment H) (base seen : Log H) (m : Replay)
    (f : Frame) (p : Decode) (current : Reflects beginning s base seen m)
    (open_ : m.failure = none) (tag : tagged f)
    (space : room f p) (count : m.cursor.marker < Std.U64.max) :
    Step h d beginning s base seen m f p (item s f p) := by
  rw [← current.now] at count
  have active := current.active
  cases flag : m.ended with
  | true =>
    rw [flag] at active
    refine ⟨_,_,_,inactive h d s active f tag seen p,?_,?_⟩
    · simp [Replay.next,open_,flag]
      exact ⟨current.now,active,current.work,current.key,current.session,current.events⟩
    · simp [same,Replay.next,open_,flag]
  | false =>
    obtain ⟨t,state⟩ : ∃ t, s.state = .Streaming t := by
      cases mode : s.state <;> simp [mode,phase,flag] at active ⊢
      rename_i old
      cases old <;> simp at active
    have run := decoded h d s f seen p t state tag space count
    cases e : event f p with
    | some body =>
      rw [e] at run
      simpa [item,state,e] using reflects h d beginning s base seen m f p t body (reply t f p)
        state current open_ tag run
    | none =>
      rw [e] at run
      obtain ⟨msg,fail⟩ := run
      refine ⟨_,_,_,pass h d s s t state f tag seen seen p _ fail,?_,?_⟩
      · simp [Replay.next,item,e,open_,flag]
        exact ⟨current.now,(by rw [active,flag]),current.work,current.key,current.session,current.events⟩
      · simp [same,Replay.next,item,e,open_,flag]

end NativeReceive

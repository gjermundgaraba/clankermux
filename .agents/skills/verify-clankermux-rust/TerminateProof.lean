import Terminate.Funs
import V2.Termination
import OutboxProof

open Aeneas Aeneas.Std Result
open V2.Client.Termination

namespace TerminateProof
open terminate

def reason : Refusal → Reason
  | .Prior k => .other k.val
  | .Desync msg => .desync msg
  | .Closed => .closed

def entry : Std.U32 × RouteState → Nat × Option Nat
  | (k,.Open p) => (k.val,some p.tx.key.val)
  | (k,.Closing) => (k.val,none)

def view (s : Locked) : Table :=
  ⟨s.pending.map fun (id,tx) => (id.val,tx.val),s.channels.val.map entry,
    s.events.map UScalar.val,s.ended.map reason⟩

structure Codec where
  encode : Encode
  payload : String → delivery.Bytes

def Fits (c : Codec) : Refusal → Prop
  | .Desync msg => msg.toByteArray.size ≤ Std.U32.max ∧
      c.encode msg = some (c.payload msg) ∧ (c.payload msg).val.length ≤ Std.U32.max
  | _ => True

theorem frame (c : Codec) (k : Std.U32) (msg : String) (fits : Fits c (.Desync msg)) :
    ∃ f, (do let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref msg
             loss_frame k t c.encode) = ok f ∧ f.header.channel = k ∧ f.header.frame_type = .Error ∧
        f.header.length.val = f.payload.val.length ∧ f.payload = c.payload msg := by
  obtain ⟨text,encoded,bound⟩ := fits
  obtain ⟨f,make,channel,tag,len,bytes⟩ := DetachProof.Bounded.frame .Error k _ bound
  refine ⟨f,?_,channel,tag,by rw [len,bytes],bytes⟩
  change msg.utf8ByteSize ≤ Std.U32.max at text
  simp [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.as_str,
    text,loss_frame,delivery.loss_frame,core.convert.IntoFrom.into,
    delivery.alloc.string.String.Insts.CoreConvertFromShared0Str.from,Rendezvous.bytesRoundtrip,
    delivery.serde_json.to_vec,encoded,core.result.Result.expect,make]

abbrev Post := Std.Usize × Frame × Option Nat × Bool

inductive Posted (c : Codec) : List (Std.U32 × RouteState) → Refusal → List Post → List Attempt → Prop
  | nil (why : Refusal) : Posted c [] why [] []
  | skip {k state entries why sent calls} (missing : target (reason why) (entry (k,state)) = none)
      (tail : Posted c entries why sent calls) : Posted c ((k,state)::entries) why sent calls
  | send {k tx entries msg sent calls} {f : Frame}
      (channel : f.header.channel = k) (tag : f.header.frame_type = .Error)
      (len : f.header.length.val = f.payload.val.length) (bytes : f.payload = c.payload msg)
      (tail : Posted c entries (.Desync msg) sent calls) :
      Posted c ((k,.Open tx)::entries) (.Desync msg)
        ((tx.tx.key,f,none,tx.tx.accepts ⟨f,none⟩)::sent) (⟨k.val,tx.tx.key.val,msg⟩::calls)

theorem count {c : Codec} {entries why sent calls} (proof : Posted c entries why sent calls) :
    sent.length = calls.length ∧ calls = (entries.map entry).filterMap (target (reason why)) := by
  induction proof with
  | nil => simp
  | skip missing tail ih => simp [missing,ih.1,ih.2]
  | send _ _ _ _ _ ih => simp [ih.1,ih.2,V2.Client.Termination.target,entry,reason]

theorem loop (c : Codec) (why : Refusal) (fits : Fits c why) (seen : Log)
    (it : alloc.vec.into_iter.IntoIter (Std.U32 × RouteState)) (xs : List (Std.U32 × RouteState))
    (data : it.val = xs) :
    ∃ sent calls, Posted c xs why sent calls ∧
      end_routes_loop it why seen c.encode = ok (why,seen ++ sent) := by
  induction xs generalizing it seen with
  | nil =>
    refine ⟨[],[],.nil _,?_⟩
    simp only [end_routes_loop.eq_def it,alloc.vec.into_iter.IteratorIntoIter.next]
    split <;> simp_all
  | cons x xs ih =>
    obtain ⟨k,state⟩ := x
    have taken : ∃ rest : alloc.vec.into_iter.IntoIter (Std.U32 × RouteState),
        alloc.vec.into_iter.IteratorIntoIter.next it = ok (some (k,state),rest) ∧ rest.val = xs := by
      simp [alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
      exact ⟨_,rfl,by simp⟩
    obtain ⟨rest,step,list⟩ := taken
    simp only [end_routes_loop.eq_def it,step,bind_ok]
    cases state with
    | Closing =>
      obtain ⟨sent,calls,post,run⟩ := ih seen rest list
      exact ⟨sent,calls,.skip rfl post,run⟩
    | Open tx =>
      cases why with
      | Prior k =>
        obtain ⟨sent,calls,post,run⟩ := ih seen rest list
        exact ⟨sent,calls,.skip rfl post,run⟩
      | Closed =>
        obtain ⟨sent,calls,post,run⟩ := ih seen rest list
        exact ⟨sent,calls,.skip rfl post,run⟩
      | Desync msg =>
        obtain ⟨f,make,channel,tag,len,bytes⟩ := frame c k msg fits
        let last : Post := (tx.tx.key,f,none,tx.tx.accepts ⟨f,none⟩)
        obtain ⟨sent,calls,post,run⟩ := ih (seen ++ [last]) rest list
        refine ⟨_,_,.send channel tag len bytes post,?_⟩
        have endPost : Port.end tx f seen = ok (seen ++ [last]) := InboxProof.finish tx f seen
        simp [last] at run
        cases text : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref msg <;> simp [text] at make
        simp [text,make,endPost,last,run]

theorem already (s : Locked) (why : Refusal) (seen : Log) (codec : Encode)
    (old : s.ended ≠ none) : end_routes s why seen codec = ok (s,seen) := by
  obtain ⟨prior,first⟩ := Option.ne_none_iff_exists'.mp old
  simp [end_routes,first,core.option.Option.is_some]

def cleared (why : Refusal) : Locked :=
  ⟨[],.from [] (by simp),none,some why⟩

theorem drain (s : Locked) (why : Refusal) (seen : Log) (c : Codec)
    (fresh : s.ended = none) (fits : Fits c why) :
    ∃ sent, end_routes s why seen c.encode = ok (cleared why,seen ++ sent) ∧
      Posted c s.channels.val why sent (stop (view s) (reason why)).2 ∧
      view (cleared why) = (stop (view s) (reason why)).1 := by
  obtain ⟨sent,calls,post,run⟩ := loop c why fits seen s.channels s.channels.val rfl
  refine ⟨sent,?_,?_,?_⟩
  · let it : alloc.vec.into_iter.IntoIter (Std.U32 × RouteState) := s.channels
    have iter : alloc.vec.IntoIteratorVec.into_iter s.channels = ok it := rfl
    change end_routes_loop it why seen c.encode = _ at run
    simp [end_routes,fresh,core.option.Option.is_some,Channels.drain_all,iter,run,Pending.clear,cleared]
  · rw [show (stop (view s) (reason why)).2 = calls from by
          rw [(count post).2];simp [view,fresh,stop]]
    exact post
  · simp [view,stop,cleared,fresh]

theorem turn (s : Locked) (why : Refusal) (seen : Log) (c : Codec)
    (enabled : s.ended = none → Fits c why) :
    ∃ next sent, end_routes s why seen c.encode = ok (next,seen ++ sent) ∧
      view next = (stop (view s) (reason why)).1 ∧
      sent.length = (stop (view s) (reason why)).2.length ∧
      next.ended = some (s.ended.getD why) := by
  cases first : s.ended with
  | some e =>
    refine ⟨s,[],?_,?_,?_,?_⟩ <;> simp [already s why seen c.encode (by simp [first]),first,view,stop]
  | none =>
    obtain ⟨sent,run,post,result⟩ := drain s why seen c first (enabled first)
    exact ⟨_,sent,run,result,(count post).1,by simp [cleared]⟩

theorem repeatStop (s : Locked) (first second : Refusal) (seen : Log) (c : Codec)
    (enabled : s.ended = none → Fits c first) :
    ∃ next sent, end_routes s first seen c.encode = ok (next,sent) ∧
      end_routes next second sent c.encode = ok (next,sent) := by
  obtain ⟨next,sent,run,_,_,notice⟩ := turn s first seen c enabled
  exact ⟨_,_,run,already next second _ _ (by simp [notice])⟩

def observed : Refusal → inbox.EgressError
  | .Prior k => .Prior k
  | .Closed => .Closed
  | .Desync msg => .Desync msg

def lossReason := Refusal.Desync V2.Client.Outbox.fullMessage

theorem reasonFields (id : Std.Usize) (msg : String) :
    reason (.Prior id) = .other id.val ∧ reason .Closed = .closed ∧
    reason (.Desync msg) = .desync msg ∧
    observed (.Prior id) = .Prior id ∧ observed .Closed = .Closed ∧
    observed (.Desync msg) = .Desync msg := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tableFields (s : Locked) :
    (view s).pending = s.pending.map (fun p => (p.1.val,p.2.val)) ∧
    (view s).channels = s.channels.val.map (fun p =>
      (p.1.val,match p.2 with | .Closing => none | .Open tx => some tx.tx.key.val)) ∧
    (view s).events = s.events.map UScalar.val ∧
    (view s).ended = s.ended.map reason := by
  refine ⟨rfl,?_,rfl,rfl⟩
  unfold view
  apply List.map_congr_left
  rintro ⟨k,slot⟩ _
  cases slot <;> rfl

open OutboxProof (claim raw)
open InboxProof (decision)

theorem pressure (conn : inbox.Connection) (wire : departure.Bytes) (prior : inbox.Posts departure.Bytes)
    (routes : Locked) (seen : Log) (c : Codec)
    (initial : conn.first = none) (fresh : routes.ended = none) (fits : Fits c lossReason)
    (full : decision conn.tx wire (claim wire) = .full) :
    let winner := cleared lossReason
    let client := {conn with later := winner.ended.map observed}
    ∃ sent, end_routes routes lossReason seen c.encode = ok (winner,seen ++ sent) ∧
      Posted c routes.channels.val lossReason sent (stop (view routes) (reason lossReason)).2 ∧
      raw client wire prior = ok (.Err (observed lossReason),
        ⟨[.Check conn.routes,.End conn.routes (observed lossReason),.Check conn.routes],prior⟩) := by
  obtain ⟨sent,actual,post,_⟩ := drain routes lossReason seen c fresh fits
  refine ⟨sent,actual,post,?_⟩
  exact OutboxProof.full {conn with later := (cleared lossReason).ended.map observed} wire prior initial full (observed lossReason) rfl

theorem raced (conn : inbox.Connection) (wire : departure.Bytes) (prior : inbox.Posts departure.Bytes)
    (routes : Locked) (seen : Log) (codec : Encode) (won : Refusal)
    (initial : conn.first = none) (first : routes.ended = some won)
    (full : decision conn.tx wire (claim wire) = .full) :
    let client := {conn with later := routes.ended.map observed}
    end_routes routes lossReason seen codec = ok (routes,seen) ∧
      raw client wire prior = ok (.Err (observed won),
        ⟨[.Check conn.routes,.End conn.routes (observed lossReason),.Check conn.routes],prior⟩) := by
  refine ⟨already _ _ _ _ (by simp [first]),?_⟩
  exact OutboxProof.full {conn with later := routes.ended.map observed} wire prior initial full (observed won)
    (by simp [first])

end TerminateProof

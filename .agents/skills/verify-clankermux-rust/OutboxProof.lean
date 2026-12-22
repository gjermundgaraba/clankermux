import InboxProof
import V2.Outbox
import Begin

open Aeneas Aeneas.Std Result
open V2.Client.Outbox V2.Detach V2.Inbox

namespace OutboxProof
open inbox InboxProof
abbrev Bytes := departure.Bytes
abbrev Port := Sender Bytes
abbrev Log := Posts Bytes

theorem dimensions :
    wire_width = ok 40#usize ∧ outgoing = ok 4194304#usize ∧ capacity = 4194304 := by
  exact ⟨rfl,rfl,rfl⟩

def claim (v : Bytes) := v.val.length + 40

theorem queue (s : Port) (f : Bytes) (seen : Log) :
    (do let w ← wire_width; Sender.send s f f.len w seen) =
      ok (reply f (decision s f (claim f)),posts s f (claim f) seen) := by
  simp [dimensions.1]
  simpa [claim] using transmit s f f.len 40#usize seen

def raw (s : Connection) (b : Bytes) (seen : Log) := do
  let cost ← wire_width
  s.send_frame b cost ⟨[],seen⟩

def history (s : Connection) (b : Bytes) :=
  result s.routes.val EgressError.Closed s.first s.later (decision s.tx b (claim b))

def after (s : Connection) (b : Bytes) (seen : Log) :=
  if s.first.isSome then seen else posts s.tx b (claim b) seen

def project : Visit → Option V2.Client.Outbox.Event
  | .Check key => some (.status key.val)
  | .End k (.Desync msg) => some (.cancel k.val msg)
  | .End _ _ => none

def answer : Outcome EgressError → Option (core.result.Result Unit EgressError)
  | .sent => some (.Ok ())
  | .refused e => some (.Err e)
  | .missingNotice => none

private theorem diagnostic :
    inbox.alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "outgoing queue full; reconnect with fresh OPENs") = ok V2.Client.Outbox.fullMessage :=
  Rendezvous.bytesRoundtrip _ _

theorem send (s : Connection) (b : Bytes) (seen : Log)
    (notice : s.first = none → decision s.tx b (claim b) = .full → s.later ≠ none) :
    ∃ r t, raw s b seen = ok (r,t) ∧ answer (history s b).1 = some r ∧
      t.calls.map project = (history s b).2.map some ∧ t.posts = after s b seen := by
  cases first : s.first with
  | some reason =>
    simp [raw,dimensions.1,Connection.send_frame,Connection.ended,history,first,
      result,after,answer,project]
  | none =>
    have tx := transmit s.tx b b.len 40#usize seen
    have charge : b.len.val + (40#usize).val = claim b := by simp [claim]
    rw [charge] at tx
    simp [raw,dimensions.1,Connection.send_frame,Connection.ended,history,first,
      result,after,tx]
    cases verdict : decision s.tx b (claim b) with
    | admitted => simp [reply,answer,project]
    | closed =>
      cases later : s.later <;> simp [reply,answer,project,lift,core.option.Option.unwrap_or]
    | full =>
      obtain ⟨e,later⟩ := Option.ne_none_iff_exists'.mp (notice first verdict)
      simp [reply,answer,project,
        diagnostic,
        end_routes,later,core.option.Option.expect]

def offered (s : Connection) (b : Bytes) :=
  match (history s b).1 with
  | .sent => none
  | .refused e => some e
  | .missingNotice => some EgressError.Closed

def wired (c : departure.Connection) (s : Connection) (key : EgressError → Std.Usize) :=
  { c with env := { c.env with sent := fun b => (offered s b).map key } }

theorem effect (s : Connection) (b : Bytes) (seen : Log)
    (notice : s.first = none → decision s.tx b (claim b) = .full → s.later ≠ none) :
    ∃ r t, raw s b seen = ok (r,t) ∧
      (match offered s b with | none => r = .Ok () | some e => r = .Err e) ∧
      t.calls.map project = (history s b).2.map some ∧ t.posts = after s b seen := by
  obtain ⟨r,t,actual,model,calls,log⟩ := send s b seen notice
  refine ⟨r,t,actual,?_,calls,log⟩
  unfold offered
  cases res : (history s b).1 <;> simp [answer,res] at model ⊢ <;> exact model.symm

theorem checked (s : Connection) (c : departure.Connection) (key : EgressError → Std.Usize)
    (body : departure.Body) (seen : Log)
    (encoder : c.env.pack = _root_.proto.frame.encode_frame Writer.twin)
    (room : ∀ b, c.env.json body = .ok b → Outgoing.admit c b.deref → 10 + b.val.length ≤ Std.Usize.max)
    (wire : V2.WireBytes) (okWire : Outgoing.start c body = .ok wire)
    (notice : ∀ b : Bytes, b.val.map U8.bv = wire →
      s.first = none → decision s.tx b (claim b) = .full → s.later ≠ none) :
    let d := wired c s key
    ∃ (b : Bytes) (t : Trace), b.val.map U8.bv = wire ∧
      t.calls.map project = (history s b).2.map some ∧ t.posts = after s b seen ∧
      let next := Outgoing.asked d body
      let final := {next with sent := next.sent ++ [.offer b]}
      match offered s b with
      | none => raw s b seen = ok (.Ok (),t) ∧ d.send_json .Request 0#u32 body = ok (.Ok (),final)
      | some e => raw s b seen = ok (.Err e,t) ∧
          d.send_json .Request 0#u32 body = ok (.Err (.Prior (key e)),final) := by
  have h := Outgoing.checked (wired c s key) body encoder room
  have okWire' : Outgoing.start (wired c s key) body = .ok wire := okWire
  rw [okWire'] at h
  obtain ⟨b,call,eq⟩ := h
  obtain ⟨r,t,actual,model,visits,log⟩ := effect s b seen (notice b eq)
  refine ⟨b,t,eq,visits,log,?_⟩
  cases code : offered s b <;> simp [code] at model <;>
    exact ⟨model ▸ actual,by simpa [Outgoing.post,Outgoing.asked,wired,code] using call⟩

theorem registered (s : Connection) (c : departure.Connection) (key : EgressError → Std.Usize)
    (ch : Std.U32) (a : departure.proto.message.Open) (seen : Log)
    (prior : c.env.atLock = none) (free : c.env.occupied ch = false)
    (notice : let b := Outgoing.opened c ch a
              s.first = none → decision s.tx b (claim b) = .full → s.later ≠ none) :
    let d := wired c s key
    let b := Outgoing.opened c ch a
    let final := Outgoing.after d [.newInbox 4194304#usize c.env.inbox,.locked,.occupied ch,
                                   .register ch c.env.inbox,.offer b]
    ∃ t : Trace,
      t.calls.map project = (history s b).2.map some ∧ t.posts = after s b seen ∧
      ((raw s b seen = ok (.Ok (),t) ∧ d.open ch a = ok (.Ok c.env.inbox,final)) ∨
       ∃ e, raw s b seen = ok (.Err e,t) ∧ d.open ch a = ok (.Err (.Prior (key e)),final)) := by
  obtain ⟨r,t,actual,model,calls,log⟩ := effect s _ seen notice
  refine ⟨t,calls,log,?_⟩
  cases code : offered s (Outgoing.opened c ch a) with
  | none =>
    simp [code] at model
    left
    refine ⟨model ▸ actual,?_⟩
    simp only [Outgoing.registration,wired,prior,free,Outgoing.openTrace,Outgoing.opened] at code ⊢
    simp [code]
  | some e =>
    simp [code] at model
    right
    refine ⟨e,model ▸ actual,?_⟩
    simp only [Outgoing.registration,wired,prior,free,Outgoing.openTrace,Outgoing.opened] at code ⊢
    simp [code]

theorem interrupted (s : Connection) (b : Bytes) (seen : Log)
    (first : s.first = none) (full : decision s.tx b (claim b) = .full) (missing : s.later = none) :
    (history s b).1 = .missingNotice ∧ raw s b seen = fail .panic := by
  have tx := transmit s.tx b b.len 40#usize seen
  have charge : b.len.val + (40#usize).val = claim b := by simp [claim]
  rw [charge,full] at tx
  simp [raw,dimensions.1,Connection.send_frame,Connection.ended,history,first,full,
    result,tx,reply,diagnostic,end_routes,missing,core.option.Option.expect,ofOption]

theorem prior (s : Connection) (b : Bytes) (seen : Log) (reason : EgressError)
    (ended : s.first = some reason) :
    raw s b seen = ok (.Err reason,⟨[.Check s.routes],seen⟩) := by
  simp [raw,dimensions.1,Connection.send_frame,Connection.ended,ended]

theorem full (s : Connection) (b : Bytes) (seen : Log)
    (first : s.first = none) (over : decision s.tx b (claim b) = .full)
    (reason : EgressError) (late : s.later = some reason) :
    raw s b seen =
      ok (.Err reason, ⟨[.Check s.routes,.End s.routes (.Desync V2.Client.Outbox.fullMessage),.Check s.routes],seen⟩) := by
  have tx := InboxProof.transmit s.tx b b.len 40#usize seen
  have charge : b.len.val + (40#usize).val = claim b := by simp [claim]
  rw [charge,over] at tx
  have noPost : InboxProof.posts s.tx b (claim b) seen = seen := by
    simp [decision,V2.Inbox.admit] at over
    simp [InboxProof.posts]
    grind
  rw [noPost] at tx
  simp [raw,dimensions.1,Connection.send_frame,Connection.ended,first,
    tx,reply,diagnostic,end_routes,late,core.option.Option.expect]

theorem refused (s : Connection) (b : Bytes) (seen : Log) (reason : EgressError)
    (first : s.first = none) (late : s.later = some reason)
    (active : s.tx.tx.closed = false) (free : s.tx.permits = some capacity) (large : capacity < claim b) :
    raw s b seen =
      ok (.Err reason, ⟨[.Check s.routes,.End s.routes (.Desync V2.Client.Outbox.fullMessage),.Check s.routes],seen⟩) := by
  apply full s b seen first _ reason late
  rw [decision,active,free]
  exact pressure _ _ _ large

namespace Example

private def connection (id : Std.I64) (data : Bytes) : departure.Connection :=
  ⟨⟨2#u32,⟨"server","1"⟩,"vt","instance",.new _,
    ⟨1048576#u64,65536#u64,4194304#u64,1048576#u64,10485760#u64,8388608#u64,256#u64,2048#u64,
     1024#u64,187#u64,64#u64,32#u64,10000#u64,10000#u64,4096#u64,16#u64⟩⟩,
   ⟨_root_.proto.frame.encode_frame Writer.twin,fun _ _ _ => .new _,fun _ => .ok data,
    none,fun _ => none,none,fun _ => false,id,2,3⟩,[]⟩

private def queue (posted : Bool) (later : Option EgressError) : Connection :=
  ⟨⟨⟨1#usize,false,fun _ => posted⟩,some 100⟩,2#usize,none,later⟩

private def key : EgressError → Std.Usize
  | .Closed => 1#usize
  | .Desync _ => 2#usize
  | .Prior k => k

private def Call (id : Std.I64) (data : Bytes) (size : Nat) (posted : Bool)
    (late : Option EgressError) (verdict : Offer) (error : Option EgressError) :=
  let s := queue posted late
  let d := wired (connection id data) s key
  let body := departure.Body.request id "list" 0
  ∃ (b : Bytes) (t : Trace) (next : departure.Connection), b.val.length = size ∧ claim b = size + 40 ∧
    decision s.tx b (claim b) = verdict ∧
    match error with
    | none => raw s b [] = ok (.Ok (),t) ∧ d.send_json .Request 0#u32 body = ok (.Ok (),next)
    | some why => raw s b [] = ok (.Err why,t) ∧
        d.send_json .Request 0#u32 body = ok (.Err (.Prior (key why)),next)

private theorem call (id : Std.I64) (data : Bytes) (size : Nat) (posted : Bool)
    (late : Option EgressError) (verdict : Offer) (error : Option EgressError)
    (length : 10 + data.val.length = size) (small : size ≤ 100)
    (offer : admit false (some 100) (size + 40) posted = verdict)
    (response : (result 2 EgressError.Closed none late verdict).1 =
      error.elim .sent Outcome.refused) :
    Call id data size posted late verdict error := by
  let s := queue posted late
  let c := connection id data
  let body := departure.Body.request id "list" 0
  let wire := V2.Client.Outgoing.packed 0 (data.val.map U8.bv)
  have fits : V2.Client.Outgoing.fits 65536 1048576 Std.Usize.max data.val.length := by
    rw [V2.Client.Outgoing.bounds]; scalar_tac
  have start : Outgoing.start c body = .ok wire := by
    simp [Outgoing.start,c,connection,Except.map,V2.Client.Outgoing.check,fits,wire]
  have width (b : Bytes) (same : b.val.map U8.bv = wire) : b.val.length = size := by
    simpa [wire,V2.Client.Outgoing.packed,V2.headerLength,V2.headerLen,length] using congrArg List.length same
  have actual (b : Bytes) (same : b.val.map U8.bv = wire) : decision s.tx b (claim b) = verdict := by
    rw [claim,width b same];exact offer
  have notice (b : Bytes) (same : b.val.map U8.bv = wire) (_ : s.first = none)
      (over : decision s.tx b (claim b) = .full) : s.later ≠ none := by
    rw [actual b same] at over
    intro absent
    change late = none at absent
    cases error <;> simp [result,over,absent] at response
  have room : ∀ b, c.env.json body = .ok b → Outgoing.admit c b.deref → 10 + b.val.length ≤ Std.Usize.max := by
    intro b eq _
    change Except.ok data = (Except.ok b : Except String Bytes) at eq
    cases eq;scalar_tac
  obtain ⟨b,t,eq,_,_,calls⟩ := checked s c key body [] rfl room wire start notice
  have model : (history s b).1 = (error.elim .sent Outcome.refused) := by
    rw [history,actual b eq]; exact response
  have outcome : offered s b = error := by
    unfold offered
    rw [model]; cases error <;> rfl
  simp only [outcome] at calls
  cases error <;> exact ⟨b,t,_,width b eq,by rw [claim,width b eq],actual b eq,calls⟩

private def short : Bytes := ⟨toStr "{\"id\":12345,\"method\":\"list\",\"params\":{}}"
  (by rw [Std.U32.max_eq]; decide +kernel)⟩

theorem stoppedOpen :
    let c := connection 1#i64 (.new _)
    let s := {c with env := {c.env with atLock := some 7#usize}}
    let a : departure.proto.message.Open := ⟨"demo",true,none,none,none⟩
    s.env.occupied 1#u32 = false ∧
    V2.Client.Outgoing.register (s.env.atLock.map UScalar.val) (s.env.occupied 1#u32) = .stopped 7 ∧
    s.open 1#u32 a = ok (.Err (.Prior 7#usize),Outgoing.after s [.newInbox 4194304#usize 3,.locked]) := by
  intro c s a
  have h := Outgoing.unavailable s 1#u32 a (.inl (by simp [s]))
  refine ⟨rfl,rfl,?_⟩
  simp only [s,c,connection,Option.map,V2.Client.Outgoing.register] at h
  obtain ⟨e,key,call⟩ := h
  have same : 7#usize = e := UScalar.eq_of_val_eq key
  exact same.symm ▸ call

theorem boundary :
    Call 12345#i64 short 50 true none .admitted none ∧
    Call 12345#i64 short 50 false none .closed (some .Closed) ∧
    Call 123456789012345#i64 ⟨toStr "{\"id\":123456789012345,\"method\":\"list\",\"params\":{}}"
      (by rw [Std.U32.max_eq]; decide +kernel)⟩ 60 true none .admitted none ∧
    Call 1234567890123456#i64 ⟨toStr "{\"id\":1234567890123456,\"method\":\"list\",\"params\":{}}"
      (by rw [Std.U32.max_eq]; decide +kernel)⟩ 61 true
      (some (.Desync V2.Client.Outbox.fullMessage)) .full (some (.Desync V2.Client.Outbox.fullMessage)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply call <;> first | rfl | decide +kernel

end Example

end OutboxProof

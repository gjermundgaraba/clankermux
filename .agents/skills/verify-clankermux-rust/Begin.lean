import Outgoing
import Reopen

open Aeneas Aeneas.Std Result departure
open V2.Client.Outgoing (register pending)

namespace Outgoing

attribute [local simp] Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from
  core.convert.IntoFrom.into departure.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  Rendezvous.bytesRoundtrip

def opened (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open) :=
  s.env.encode .Open ch (.openChannel a)

def after (s : Connection) (trace : List Observed) := {s with sent := s.sent ++ trace}

theorem budget :
    departure.ATTACHMENT_QUEUE_BYTES = ok 4194304#usize ∧
    inbox.bound = ok 4194304#usize ∧ V2.Inbox.budget = 4194304 := by
  refine ⟨?_,InboxProof.layout.2⟩
  have mul (x y z : Std.Usize) (eq : x.val * y.val = z.val) : x * y = ok z := by
    have spec := UScalar.mul_spec (x := x) (y := y) (by rw [eq]; scalar_tac)
    cases run : x * y <;> simp [run] at spec ⊢
    exact UScalar.eq_of_val_eq (by scalar_tac)
  simp only [departure.ATTACHMENT_QUEUE_BYTES, mul 4#usize 1024#usize 4096#usize (by scalar_tac),
    mul 4096#usize 1024#usize 4194304#usize (by scalar_tac), bind_ok]

def openTrace (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open) : List Observed :=
  [.newInbox 4194304#usize s.env.inbox,.locked,.occupied ch,
    .register ch s.env.inbox,.offer (opened s ch a)]

theorem registration (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open) :
    let first : List Observed := [.newInbox 4194304#usize s.env.inbox,.locked]
    s.open ch a =
      match s.env.atLock with
      | some e => ok (.Err (.Prior e),after s first)
      | none =>
        if s.env.occupied ch then
          ok (.Err (.Protocol "attachment channel is still open"),after s (first ++ [.occupied ch]))
        else ok (match s.env.sent (opened s ch a) with
          | some e => .Err (.Prior e)
          | none => .Ok s.env.inbox,after s (openTrace s ch a)) := by
  cases atLock : s.env.atLock <;> cases busy : s.env.occupied ch <;>
    simp [Connection.open,budget.1,Connection.channel,Connection.at_lock,Connection.occupied,
      Connection.register,attached,note,atLock,busy,after]
  have cmp : departure.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq .Open .Request = ok false := rfl
  cases result : s.env.sent (opened s ch a) <;>
    simp [Connection.send_json,cmp,
      encode_json_frame,departure.tag,Connection.send_frame,openTrace,opened] at result ⊢ <;>
    simp [result]

theorem claimed (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open)
    (available : register (s.env.atLock.map UScalar.val) (s.env.occupied ch) = .claim) :
    ∃ r, s.open ch a = ok (r,after s (openTrace s ch a)) ∧
      (r = .Ok s.env.inbox ↔ s.env.sent (opened s ch a) = none) := by
  obtain ⟨first,second⟩ := (V2.Client.Outgoing.available _ _).mp available
  simp at first
  cases result : s.env.sent (opened s ch a) <;> simp [registration,first,second,result]

theorem login (auto : Bool) (s : Connection) (shell : client_step.Login) {H : Type} (a : client_step.Attachment H)
    (h : client_step.Handler H) (d : core.default.Default H) (conn : client_step.Connection)
    (available : register (s.env.atLock.map UScalar.val) (s.env.occupied 1#u32) = .claim) :
    ∃ n r, client_step.login h d auto shell a conn =
        ok ((1#u32,Handshake.cli auto conn.welcome shell a),Handshake.put a conn.welcome n) ∧
      s.open 1#u32 (Handshake.cli auto conn.welcome shell a) = ok (r,after s (openTrace s 1#u32 (Handshake.cli auto conn.welcome shell a))) ∧
      (r = .Ok s.env.inbox ↔ s.env.sent (opened s 1#u32 (Handshake.cli auto conn.welcome shell a)) = none) := by
  obtain ⟨n,submitted,_⟩ := Handshake.submitted h d auto shell a conn
  obtain ⟨r,call,result⟩ := claimed s _ (Handshake.cli auto conn.welcome shell a) available
  exact ⟨n,r,submitted,call,result⟩

def allocated (s : Connection) : List Observed :=
  [.allocate s.env.next,.pair s.env.reply,.locked]

def before (s : Connection) :=
  after s (allocated s ++ [.insert s.env.next s.env.reply])

def payload (s : Connection) (method : Str) (params : Object) : Body :=
  .request s.env.next (String.fromUTF8Lossy ⟨(method.val.map fun b => UInt8.ofNat b.val).toArray⟩) params

theorem begin (s : Connection) (method : Str) (params : Object) :
    s.begin method params = (match s.env.atLock with
      | some e => ok (.Err (.Prior e),after s (allocated s))
      | none => do
        let (r,next) ← (before s).send_json .Request 0#u32 (payload s method params)
        match r with
        | .Ok _ => ok (.Ok ⟨s.env.next,s.env.reply⟩,next)
        | .Err e => ok (.Err e,after next [.remove s.env.next])) := by
  cases prior : s.env.atLock <;>
    simp [Connection.begin,Connection.allocate,Connection.reply_pair,Connection.at_lock,
      Connection.insert,Connection.remove,departure.request,prior,note,before,allocated,after,
      payload,gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  rfl

theorem order (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open) :
    openTrace s ch a =
      [.newInbox 4194304#usize s.env.inbox,.locked,.occupied ch,.register ch s.env.inbox,
        .offer (s.env.encode .Open ch (.openChannel a))] ∧
    (before s).sent = s.sent ++ [.allocate s.env.next,.pair s.env.reply,.locked,
      .insert s.env.next s.env.reply] ∧
    (before s).welcome = s.welcome ∧ (before s).env = s.env := by
  simp [openTrace,opened,before,after,allocated]

def pendingTrace (s : Connection) (sent : Bool) (calls : List Observed) : List Observed :=
  let insert := Observed.insert s.env.next s.env.reply
  match pending s.env.atLock.isSome sent with
  | .untouched => []
  | .inserted => insert :: calls
  | .remove => insert :: calls ++ [.remove s.env.next]

theorem submit (s : Connection) (method : Str) (params : Object)
    (encoder : s.env.pack = _root_.proto.frame.encode_frame Writer.twin)
    (room : ∀ b, s.env.json (payload s method params) = .ok b → admit s b.deref →
      10 + b.val.length ≤ Std.Usize.max) :
    let body := payload s method params
    let id := s.env.next
    let events := s.sent ++ allocated s
    match s.env.atLock with
    | some e => pendingTrace s false [] = [] ∧
        s.begin method params = ok (.Err (.Prior e),after s (allocated s))
    | none =>
      match start s body with
      | .error why => ∃ e next,
          failure e = why ∧
          s.begin method params = ok (.Err e,next) ∧
          next.sent = events ++ pendingTrace s false
            (.serialize body :: match s.env.json body with | .ok _ => [.ended] | .error _ => [])
      | .ok wire => ∃ frame next result,
          frame.val.map U8.bv = wire ∧
          s.begin method params = ok (result,next) ∧
          match s.env.sent frame with
          | none => result = .Ok ⟨id,s.env.reply⟩ ∧
              next.sent = events ++ pendingTrace s true [.serialize body,.offer frame]
          | some e => result = .Err (.Prior e) ∧
              next.sent = events ++ pendingTrace s false [.serialize body,.offer frame] := by
  simp only [begin]
  let body := payload s method params
  cases prior : s.env.atLock with
  | some reason => simp [pendingTrace,prior,pending]
  | none =>
    have checked := Outgoing.checked (before s) body encoder room
    have same : start (before s) body = start s body := rfl
    rw [same] at checked
    cases plan : start s body with
    | error why =>
      rw [plan] at checked
      obtain ⟨e,next,call,result,sent⟩ := checked
      refine ⟨e,after next [.remove s.env.next],result,?_,?_⟩
      · simp [body] at call; simp [call]
      · simp [after,sent,before,body,pendingTrace,prior,pending];rfl
    | ok wire =>
      rw [plan] at checked
      obtain ⟨frame,call,wire⟩ := checked
      cases verdict : s.env.sent frame with
      | none =>
        refine ⟨frame,(post (asked (before s) body) frame).2,.Ok ⟨s.env.next,s.env.reply⟩,wire,?_,?_⟩
        · simp [body] at call
          rw [call]
          simp [post,before,asked,after,verdict,body]
        · simp [post,before,asked,after,pendingTrace,prior,pending,body,verdict]
      | some e =>
        refine ⟨frame,after (post (asked (before s) body) frame).2 [.remove s.env.next],
          .Err (.Prior e),wire,?_,?_⟩
        · simp [body] at call
          rw [call]
          simp [post,before,asked,after,verdict,body]
        · simp [post,before,asked,after,pendingTrace,prior,pending,body,verdict]

theorem method (s : Connection) (label : String) (bound : label.toByteArray.size ≤ Std.U32.max)
    (params : Object) :
    payload s (toStr label bound) params = .request s.env.next label params := by
  have eq := Rendezvous.bytesRoundtrip label bound
  simp only [gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from] at eq
  simp [payload,show String.fromUTF8Lossy
      ⟨((toStr label bound).val.map fun b => UInt8.ofNat b.val).toArray⟩ = label from by simpa using eq]

theorem unavailable (s : Connection) (ch : Std.U32) (a : departure.proto.message.Open)
    (blocked : s.env.atLock ≠ none ∨ s.env.occupied ch) :
    let first : List Observed := [.newInbox 4194304#usize s.env.inbox,.locked]
    match register (s.env.atLock.map UScalar.val) (s.env.occupied ch) with
    | .stopped k => ∃ e : Std.Usize, k = e.val ∧ s.open ch a = ok (.Err (.Prior e),after s first)
    | .busy => s.open ch a = ok (.Err (.Protocol "attachment channel is still open"),
        after s (first ++ [.occupied ch]))
    | .claim => False := by
  cases prior : s.env.atLock <;> cases busy : s.env.occupied ch <;>
    simp [register,busy,prior,registration] at blocked ⊢

end Outgoing

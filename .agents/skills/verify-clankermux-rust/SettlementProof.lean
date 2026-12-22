import V2.Settlement
import Settle.Funs
import ArrivalProof

open Aeneas Aeneas.Std Result
namespace SettlementProof
open settle V2.Client.Settlement

abbrev Problem := Failure Initial ErrorMessage Std.Usize

def translated : Problem → ReceiptError
  | .localError e => .Initial e
  | .closed => .Closed
  | .ended k => .Ended k
  | .server e => .Server e
  | .malformed label e => .Protocol label e

def expected {T : Type} : Except Problem T → core.result.Result T ReceiptError
  | .ok value => .Ok value
  | .error e => .Err (translated e)

def answer : arrival.Response → Except ErrorMessage Value
  | .Ok value => .ok value
  | .Err e => .error e

def replies (s : Connection) (rx : Receiver) := (s.answered rx).map answer

def after (s : Connection) (rx : Receiver) :=
  let heard := s.note (.wait rx)
  if (s.answered rx).isSome then heard else heard.note .status

theorem finish (s : Connection) (reply : Reply) :
    s.finish reply =
      ok (expected (V2.Client.Settlement.finish s.endedWith (replies s reply.rx)),after s reply.rx) := by
  cases seen : s.answered reply.rx with
  | none =>
    cases status : s.endedWith <;>
      simp [Connection.finish,Connection.awaited,Connection.ended,Connection.note,seen,status,
        core.option.Option.unwrap_or,lift,expected,translated,replies,after,V2.Client.Settlement.finish]
  | some r =>
    cases r <;>
      simp [Connection.finish,Connection.awaited,seen,answer,expected,translated,replies,after,
        V2.Client.Settlement.finish,core.convert.IntoFrom.into,
        ReceiptError.Insts.CoreConvertFromErrorMessage.from]

def start : core.result.Result departure.Reply Initial → Except Initial Nat
  | .Ok r => .ok r.rx
  | .Err e => .error e

def advance (s : Connection) (phase : Except Initial Nat) :=
  match phase with
  | .ok rx => after s rx
  | .error _ => s

def model (s : Connection) (phase : Except Initial Nat) :=
  V2.Client.Settlement.request phase (replies s) s.endedWith

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

theorem request (s : Connection) (method : Str) (params : Object) (r : core.result.Result departure.Reply Initial)
    (next : departure.Connection) (beginning : s.source.begin method params = ok (r,next)) :
    s.request method params = ok (expected (model s (start r)),advance {s with source := next} (start r)) := by
  cases r <;>
    simp [Connection.request,Connection.begin,beginning,finish,start,expected,translated,advance,model,
      V2.Client.Settlement.request,replies]

def parsedState (s : Connection) : Except Problem Value → Connection
  | .ok v => s.note (.decode v)
  | .error _ => s

theorem decoded (s next : Connection) (label : String) (bound : label.toByteArray.size ≤ Std.U32.max)
    (params : Object) (r : Except Problem Value)
    (raw : s.request (toStr label bound) params = ok (expected r,next)) :
    s.call (toStr label bound) params =
      ok (expected (V2.Client.Settlement.call label r next.parse),parsedState next r) := by
  rw [Connection.call,raw]
  cases r with
  | error e => simp [expected,V2.Client.Settlement.call,parsedState]
  | ok v =>
    cases parser : next.parse v <;>
      simp [Connection.typed,parser,expected,V2.Client.Settlement.call,parsedState,translated,
        core.result.Result.map_err,Connection.call.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeReceiptError.call_once,
        core.convert.IntoFrom.into,settle.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        Rendezvous.bytesRoundtrip]

theorem call (s : Connection) (label : String) (bound : label.toByteArray.size ≤ Std.U32.max)
    (params : Object) (r : core.result.Result departure.Reply Initial)
    (next : departure.Connection) (beginning : s.source.begin (toStr label bound) params = ok (r,next)) :
    let pending := advance {s with source := next} (start r)
    let response := model s (start r)
    s.call (toStr label bound) params =
      ok (expected (V2.Client.Settlement.call label response s.parse),parsedState pending response) := by
  have run := decoded s _ label bound params _ (request s _ _ r next beginning)
  have eq : (advance {s with source := next} (start r)).parse = s.parse := by
    cases r with
    | Err => rfl
    | Ok reply => simp [advance,start,after,Connection.note];split <;> rfl
  rw [eq] at run
  exact run

theorem received (s : Connection) (next : departure.Connection) (label : String)
    (bound : label.toByteArray.size ≤ Std.U32.max) (params : Object)
    (r : arrival.Locked) (tx : arrival.Endpoint arrival.Response) (value : Value)
    (f : arrival.Frame) (p : arrival.Parser) (seen : arrival.Posted) (calls : arrival.Calls)
    (free : ∀ other, (s.source.env.next,other) ∉ r.pending)
    (paired : tx.key.val = s.source.env.reply) (initial : s.source.env.atLock = none)
    (offered : (Outgoing.before s.source).send_json .Request 0#u32
      (Outgoing.payload s.source (toStr label bound) params) = ok (.Ok (),next))
    (live : r.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Reply)
    (parsed : p.reply f = .ok ⟨s.source.env.next,value⟩)
    (accepted : tx.accepted (.Ok value)) (resumed : s.answered tx.key.val = some (.Ok value)) :
    let done := {s with source := next, history := s.history ++ [.wait tx.key.val,.decode value]}
    ArrivalProof.process {r with pending := (s.source.env.next,tx) :: r.pending} f p seen calls =
      ok (.Ok (),r,seen,calls ++ [(tx.key,.Ok value,true)]) ∧
    s.call (toStr label bound) params =
      ok ((match s.parse value with
        | .ok typed => .Ok typed
        | .error e => .Err (.Protocol label e)),done) := by
  obtain ⟨beginning,_,delivery⟩ := ArrivalProof.matched s.source next _ params r tx value f p seen calls
    free paired initial offered live zero kind parsed
  rw [accepted] at delivery
  refine ⟨delivery,?_⟩
  rw [call s label bound params _ _ beginning]
  cases outcome : s.parse value <;>
    simp [model,start,replies,resumed,answer,advance,after,Connection.note,parsedState,expected,
      V2.Client.Settlement.request,V2.Client.Settlement.finish,V2.Client.Settlement.call,outcome,translated]

theorem rejected (s : Connection) (r : arrival.Locked) (tx : arrival.Endpoint arrival.Response)
    (id : Std.I64) (f : arrival.Frame) (p : arrival.Parser) (e : ErrorMessage)
    (seen : arrival.Posted) (calls : arrival.Calls)
    (free : ∀ other, (id,other) ∉ r.pending) (live : r.ended = none)
    (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Error)
    (parsed : p.error f = .ok e) (specific : e.id = some id)
    (accepted : tx.accepted (.Err e)) (resumed : s.answered tx.key.val = some (.Err e)) :
    ArrivalProof.process {r with pending := (id,tx) :: r.pending} f p seen calls =
      ok (.Ok (),r,seen,calls ++ [(tx.key,.Err e,true)]) ∧
    s.finish ⟨id,tx.key.val⟩ = ok (.Err (.Server e),s.note (.wait tx.key.val)) := by
  have delivered := ArrivalProof.failure r tx id f p e seen calls free live zero kind parsed specific
  rw [accepted] at delivered
  refine ⟨delivered,?_⟩
  simp [finish,replies,answer,resumed,V2.Client.Settlement.finish,expected,translated,after]

theorem noSender (s : Connection) (id : Std.I64) (rx : Receiver) (canceled : s.answered rx = none) :
    s.finish ⟨id,rx⟩ =
      ok (.Err (match s.endedWith with | none => .Closed | some e => .Ended e),
          (s.note (.wait rx)).note .status) := by
  cases h : s.endedWith <;>
    simp [finish,replies,canceled,h,V2.Client.Settlement.finish,expected,translated,after]

theorem submitted (s : Connection) (label : String) (bound : label.toByteArray.size ≤ Std.U32.max)
    (params : Object) (encoder : s.source.env.pack = _root_.proto.frame.encode_frame Writer.twin)
    (room : ∀ b, s.source.env.json (Outgoing.payload s.source (toStr label bound) params) = .ok b →
      Outgoing.admit s.source b.deref → 10 + b.val.length ≤ Std.Usize.max) :
    ∃ r next, s.source.begin (toStr label bound) params = ok (r,next) ∧
      let pending := advance {s with source := next} (start r)
      let response := model s (start r)
      s.request (toStr label bound) params = ok (expected response,pending) ∧
      s.call (toStr label bound) params =
        ok (expected (V2.Client.Settlement.call label response s.parse),parsedState pending response) := by
  have initial : ∃ r next, s.source.begin (toStr label bound) params = ok (r,next) := by
    have state := Outgoing.submit s.source (toStr label bound) params encoder room
    dsimp only at state
    split at state
    · exact ⟨_,_,state.2⟩
    · split at state
      · obtain ⟨e,next,_,run,_⟩ := state
        exact ⟨_,_,run⟩
      · obtain ⟨frame,next,result,_,run,_⟩ := state
        exact ⟨_,_,run⟩
  obtain ⟨r,next,beginning⟩ := initial
  exact ⟨r,next,beginning,request s _ _ _ _ beginning,call s label bound params _ _ beginning⟩

theorem early (s : Connection) (label : String) (bound : label.toByteArray.size ≤ Std.U32.max)
    (params : Object) (next : departure.Connection) (e : Initial)
    (failure : s.source.begin (toStr label bound) params = ok (.Err e,next)) :
    s.call (toStr label bound) params = ok (.Err (.Initial e),{s with source := next}) := by
  rw [call _ _ _ _ _ _ failure]
  rfl

theorem physical (s : Connection) (id : Std.I64) (a b : Receiver)
    (one two : Value) (first : s.answered a = some (.Ok one)) (second : s.answered b = some (.Ok two))
    (distinct : one ≠ two) :
    a ≠ b ∧ s.finish ⟨id,a⟩ = ok (.Ok one,s.note (.wait a)) ∧
      s.finish ⟨id,b⟩ = ok (.Ok two,s.note (.wait b)) := by
  have ne : a ≠ b := by
    rintro rfl
    simp [first] at second
    exact distinct second
  exact ⟨ne,by simp [finish,replies,answer,first,V2.Client.Settlement.finish,expected,after],
    by simp [finish,replies,answer,second,V2.Client.Settlement.finish,expected,after]⟩

end SettlementProof

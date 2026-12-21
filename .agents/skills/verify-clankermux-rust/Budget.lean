import V2.BudgetJoin
import V2.SessionJson
import PagesView
import V2.Writing
import Conn
import Subscription

open Aeneas Aeneas.Std Result

namespace Budget
open gate

def Encoded (bytes : Slice Std.U8) (size : Nat) :=
  (Slice.len bytes).val = V2.headerLen + size ∧ size < 2^32

theorem records (bytes : Slice Std.U8) (n : Nat) (encoded : Encoded bytes n) :
    ∃ length, Slice.len bytes - gate.proto.frame.HEADER_LEN = ok length ∧ length.val = n := by
  have total : (Slice.len bytes).val = gate.proto.frame.HEADER_LEN.val + n := by
    simpa [Encoded, V2.headerLen, gate.proto.frame.HEADER_LEN] using encoded.1
  obtain ⟨length, sub, value⟩ := checkedDiff (Slice.len bytes) gate.proto.frame.HEADER_LEN (by omega)
  exact ⟨length, sub, by omega⟩

def details (writer : Writer) (size : Nat) (message : String) :=
  V2.Writing.detail writer.max_frame.val size message "error details exceed max_frame"

theorem errorFrame (w : Writer) (ch : Std.U32) (id : Option Std.I64)
    (code : gate.proto.message.ErrorCode) (msg : String)
    {size : Nat} (valid : Encoded w.error size) :
    w.error_frame ch id (code, msg) =
      ok (.Error, ch, ⟨id, code, details w size msg⟩) := by
  obtain ⟨n, sub, value⟩ := records w.error size valid
  simp only [Writer.error_frame, sub, bind_ok, core.convert.IntoFrom.into,
    Rendezvous.bytesRoundtrip, details, V2.Writing.detail]
  have same : n ≤ w.max_frame ↔ size ≤ w.max_frame.val := by rw [← value];rfl
  by_cases small : size ≤ w.max_frame.val <;> simp [same, small]

theorem contexts (w : Writer) (ch : Std.U32) (id : Std.I64)
    (code : gate.proto.message.ErrorCode) (msg : String)
    {size : Nat} (valid : Encoded w.error size) :
    let text := details w size msg
    w.fatal code msg = ok (true, .Error, 0#u32, ⟨none, code, text⟩) ∧
    w.reject id (code, msg) = ok (false, .Error, 0#u32, ⟨some id, code, text⟩) ∧
    Writer.impl.error w ch code msg = ok (false, .Error, ch, ⟨none, code, text⟩) := by
  simp [Writer.fatal, Writer.reject, Writer.impl.error, fun c i => errorFrame w c i code msg valid]

theorem reply (w : Writer) (id : Std.I64) {T : Type} (payload : T)
    {size error : Nat} (encoded : Encoded w.reply size)
    (fail : size > w.max_frame.val → Encoded w.error error) :
    Writer.impl.reply w id payload = ok (
      if size ≤ w.max_frame.val then .Ok (.Reply, 0#u32, ⟨id, payload⟩)
      else .Err (false, .Error, 0#u32, ⟨some id, .LimitExceeded, details w error "reply exceeds max_frame"⟩)) := by
  obtain ⟨n, sub, value⟩ := records w.reply size encoded
  simp [Writer.impl.reply, Writer.send_reply, sub, core.convert.IntoFrom.into, Rendezvous.bytesRoundtrip, value]
  by_cases large : w.max_frame.val < size
  · simp [large, Nat.not_le.mpr large, Writer.reject, errorFrame w _ _ _ _ (fail large)]
  · simp [large, Nat.le_of_not_gt large]

def reserve (len : Nat) (wide : Bool) :=
  if wide then max (len + (V2.headerLen + 37)) 128 else 128

theorem rawReply (w : Writer) (id : Std.I64) {T : Type} (payload : T) (len : Std.Usize) (wide : Bool)
    (room : wide → UScalar.inBounds .Usize (len.val + (V2.headerLen + 37))) :
    ∃ cap : Std.Usize, cap.val = reserve len.val wide ∧
      w.reply_raw id payload len wide = (do
        let out ← Writer.impl.reply w id payload
        ok (cap, out)) := by
  cases wide with
  | false => exact ⟨128#usize, rfl, rfl⟩
  | true =>
    obtain ⟨extra, overhead, cost⟩ := checkedSum gate.proto.frame.HEADER_LEN 37#usize
      (show UScalar.inBounds .Usize (V2.headerLen + 37) by simp [V2.headerLen]; scalar_tac)
      (by simp [gate.proto.frame.HEADER_LEN, V2.headerLen])
    obtain ⟨n, added, size⟩ := checkedSum len extra (room rfl) (by rw [cost])
    refine ⟨core.cmp.impls.OrdUsize.max n 128#usize, ?_, ?_⟩
    · simp only [reserve, ↓reduceIte, ← size, core.cmp.impls.OrdUsize.max]
      split <;> scalar_tac
    · simp only [Writer.reply_raw, Writer.reply_raw.MAX_OVERHEAD, overhead, added, bind_ok,
        lift, Writer.impl.reply, ↓reduceIte]

abbrev Failure := Bool × gate.proto.frame.FrameType × Std.U32 × gate.proto.message.ErrorMessage
abbrev Attempt (T : Type) := core.result.Result
  (gate.proto.frame.FrameType × Std.U32 × gate.proto.message.Reply T) Failure

def directedTo (f : Failure) := (f.2.2.1.bv, f.2.2.2.id.map (·.val), f.1)

theorem routes (w : Writer) (ch : Std.U32) (id : Std.I64)
    (code : gate.proto.message.ErrorCode) (msg : String)
    {size : Nat} (valid : Encoded w.error size) :
    (directedTo <$> w.fatal code msg) = ok (V2.Writing.target .fatal) ∧
    (directedTo <$> w.reject id (code, msg)) = ok (V2.Writing.target (.request id.val)) ∧
    (directedTo <$> Writer.impl.error w ch code msg) = ok (V2.Writing.target (.attachment ch.bv)) := by
  obtain ⟨fatal, reject, error⟩ := contexts w ch id code msg valid
  rw [fatal, reject, error]
  simp [map_eq_bind_pure_comp, directedTo, V2.Writing.target]
  exact ⟨rfl, rfl, rfl⟩

def disposition {T : Type} : Attempt T → Option (Int × Except V2.ErrorCode T)
  | .Ok (.Reply, ch, reply) => if ch.val = 0 then some (reply.id.val, .ok reply.result) else none
  | .Err (false, .Error, ch, e) =>
    if ch.val = 0 then e.id.map (fun id => (id.val, .error (Admission.error e.code))) else none
  | _ => none

theorem reports (w : Writer) (id : Std.I64) {T : Type} (payload : T)
    {size error : Nat} (encoded : Encoded w.reply size)
    (fail : size > w.max_frame.val → Encoded w.error error) :
    ∃ out, Writer.impl.reply w id payload = ok out ∧
      disposition out = some (V2.Writing.reply w.max_frame.val size id.val payload) := by
  refine ⟨_, reply w id payload encoded fail, ?_⟩
  unfold V2.Writing.reply
  split <;> rfl

theorem json (w : Writer) (id : Std.I64) (result : V2.Json)
    (encoded : Encoded w.reply (V2.Payload.replyObject id.val result).bytes)
    (fail : (V2.Payload.replyObject id.val result).bytes > w.max_frame.val →
      Encoded w.error (V2.Payload.errorObject (some id.val) .limitExceeded "reply exceeds max_frame").bytes) :
    ∃ out, Writer.impl.reply w id result = ok out ∧
      disposition out = some (V2.Writing.reply w.max_frame.val
        (V2.Payload.replyObject id.val result).bytes id.val result) :=
  reports w id result encoded fail

open entry.journal entry.proto.message

def replyCall (w : gate.Writer) : Call → Result (Attempt Subscribed)
  | .Reply i payload => gate.Writer.impl.reply w i payload
  | _ => fail .undef

def replyJson : Call → Option V2.Json
  | .Reply id ⟨some sessions, next, oldest, latest, none⟩ =>
    some (V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
      ⟨oldest.val, latest.val⟩ (.inl ⟨sessions.val.map Pages.project, next⟩)))
  | .Reply id ⟨none, none, oldest, latest, some gap⟩ =>
    some (V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
      ⟨oldest.val, latest.val⟩ (.inr gap)))
  | _ => none

def selectedBody : Attempt Subscribed → Option V2.Json
  | .Ok (.Reply, ch, a) =>
    if ch.val = 0 then replyJson (.Reply a.id a.result) else none
  | .Err (false, .Error, ch, f) =>
    if ch.val = 0 then some (V2.Payload.errorObject (f.id.map (·.val)) (Admission.error f.code) f.message)
    else none
  | _ => none

def oversizeError (id : Int) :=
  V2.Payload.errorObject (some id) .limitExceeded "reply exceeds max_frame"

def replaced (limit : Nat) (id : Int) :=
  V2.Payload.errorObject (some id) .limitExceeded
    (V2.Writing.detail limit (oversizeError id).bytes "reply exceeds max_frame" "error details exceed max_frame")

theorem page {r : entry.journal.Registry} {xs d s}
    (h : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (j : entry.journal.Writer) (id : Std.I64) (p : Page) (active : Bool)
    (prior : Journal.Subscribers) (room : prior.val.length < Std.Usize.max) :
    let cut := Journal.publicationCut r.config.limits xs
    let page : V2.Pages.Page := ⟨p.sessions.val.map Pages.project, p.next⟩
    let body := V2.Payload.replyObject id.val (V2.Payload.subscribedObject V2.Payload.sessionObject
      cut (.inl page))
    ∃ next last sub, entry.journal.request r j id ⟨none, none⟩ active s p prior = ok (last, true, next) ∧
      next.val = prior.val ++ (if active then [] else [last]) ∧
      last.id = j.id ∧ last.remaining = j.remaining ∧ last.trace.items = j.trace.items ++ [.Reply id sub] ∧
      replyJson (.Reply id sub) = some body ∧
      body.compact = V2.Pages.payload V2.Payload.sessionObject page id.val
        (some (cut.oldest, cut.latest)) := by
  intro cut page body
  obtain ⟨oldest, latest, low, high, serves⟩ :=
    Journal.dispatch h bound j id ⟨none, none⟩ active p prior room
  cases active <;>
    simp only [Journal.decision, Option.map_none, V2.Journal.subscribe, Journal.serves,
      V2.Journal.Decision.install, V2.Journal.Decision.replay, Journal.complete, Journal.firstCall,
      List.length_nil, Nat.zero_le, decide_true, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at serves
  all_goals
    obtain ⟨next, actual, installed⟩ := serves
    refine ⟨next, _, Journal.replyFor oldest latest p .page, actual, ?_, rfl, rfl, ?_, ?_, V2.Pages.subscriptionPayload _ _ _ _⟩
    · exact installed
    · simp [Journal.attempts]
    · simp only [replyJson, Journal.replyFor, low, high]
      rfl

end Budget

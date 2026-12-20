import V2.Inbox
import Inbox.Funs
import DetachProof
open Aeneas Aeneas.Std Result
open V2.Inbox V2.Detach
namespace inbox.SenderFrame

def send (s : Sender Frame) (f : Frame) (n : Std.Usize) (seen : Posts Frame) := do
  let cost ← width
  Sender.send s f n cost seen

abbrev «end» := @Sender.end Frame

end inbox.SenderFrame

namespace InboxProof
open inbox

abbrev Port := Sender Frame
abbrev Count := Std.Usize

theorem layout :
    core.mem.size_of (Queued Frame) = ok 56#usize ∧ inbox.bound = ok 4194304#usize ∧ budget = 4194304 := by
  exact ⟨rfl, rfl, rfl⟩

private theorem checked (x : Nat) :
    Option.ofResult (UScalar.tryMk .Usize x) = UScalar.tryMkOpt .Usize x := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt .Usize x <;> simp [Option.ofResult]

private theorem checked_add (a b : Std.Usize) :
    Usize.checked_add a b = UScalar.tryMkOpt .Usize (a.val + b.val) :=
  checked _

def narrow (T : Type) (n w : Count) : Result (Option Std.U32) := do
  let total ← lift (Usize.checked_add n w)
  inbox.core.option.Option.and_then
    (Sender.send.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32 T) total ()

theorem convert (T : Type) (n : Count) :
    ∃ out, Sender.send.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once (T := T) () n = ok out ∧
      out.map UScalar.val = if n.val < 2^32 then some n.val else none := by
  obtain ⟨r, cast, room, big⟩ := specResult
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  rw [Sender.send.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once, cast]
  rw [Std.U32.max_eq] at room big
  split
  · obtain ⟨n', rfl, eq⟩ := room (by omega)
    exact ⟨some n', by simp [core.result.Result.ok], by simp [eq]⟩
  · rw [big (by omega)]
    exact ⟨none, by simp [core.result.Result.ok], rfl⟩

theorem wide (T : Type) (n w : Count) :
    ∃ out, narrow T n w = ok out ∧ out.map UScalar.val =
      if n.val + w.val < 2^32 then some (n.val + w.val) else none := by
  rw [narrow, checked_add]
  simp only [lift, UScalar.tryMkOpt]
  split
  · simp only [inbox.core.option.Option.and_then, bind_ok]
    rename_i h
    simpa [UScalar.ofNatCore_val_eq] using convert T
      (UScalar.ofNatCore (ty := .Usize) (n.val + w.val) (of_decide_eq_true h))
  · rename_i h
    have bound : 2^32 ≤ 2^System.Platform.numBits := by scalar_tac
    simp [UScalar.check_bounds] at h
    have big : ¬n.val + w.val < 2^32 := by omega
    exact ⟨none, by simp [inbox.core.option.Option.and_then], by rw [ite_eq_right big]; rfl⟩

theorem finish (s : Port) (f : Frame) (seen : Posts Frame) :
    SenderFrame.end s f seen = ok (seen ++ [(s.tx.key, f, none, s.tx.accepts ⟨f,none⟩)]) := by
  simp [SenderFrame.end, Sender.end, post]

def decision {T : Type} (s : Sender T) (f : T) (total : Nat) : Offer :=
  V2.Inbox.admit s.tx.closed s.permits total (s.tx.accepts ⟨f,some total⟩)

def reply {T : Type} (f : T) : Offer → core.result.Result Unit (SendError T)
  | .closed => .Err .Closed
  | .full => .Err (.Full f)
  | .admitted => .Ok ()

def posts {T : Type} (s : Sender T) (f : T) (total : Nat) (seen : Posts T) : Posts T :=
  if !s.tx.closed && reserved s.permits total then
    seen ++ [(s.tx.key, f, some total, s.tx.accepts ⟨f,some total⟩)]
  else seen

theorem replyFields (f : Frame) (v : Offer) :
    match v with
    | .admitted => reply f v = .Ok () ∧ DetachProof.response v = .Ready
    | .closed => reply f v = .Err .Closed ∧ DetachProof.response v = .Closed
    | .full => reply f v = .Err (.Full f) ∧ DetachProof.response v = .Full := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem transmit {T : Type} (s : Sender T) (f : T) (n w : Count) (seen : Posts T) :
    Sender.send s f n w seen =
      ok (reply f (decision s f (n.val + w.val)), posts s f (n.val + w.val) seen) := by
  rw [Sender.send]
  cases check : s.tx.closed
  case true =>
    simp [tokio.sync.mpsc.unbounded.UnboundedSender.is_closed, check,
      decision, V2.Inbox.admit, reply, posts]
  obtain ⟨charge, cast, fits⟩ := wide T n w
  simp only [tokio.sync.mpsc.unbounded.UnboundedSender.is_closed, check,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  unfold narrow at cast
  simp only [lift, bind_ok] at cast ⊢
  rw [cast]
  split at fits
  · rename_i small
    simp at small
    obtain ⟨c,rfl,val⟩ := Option.map_eq_some_iff.mp fits
    cases free : s.permits with
    | none =>
      simp [alloc.sync.Arc.Insts.CoreCloneClone.clone, free,
        tokio.sync.semaphore.Semaphore.try_acquire_many_owned, decision, check, V2.Inbox.admit,
        reserved, reply, posts]
    | some amount =>
      by_cases enough : n.val + w.val ≤ amount
      all_goals cases accepts : s.tx.accepts ⟨f,some (n.val + w.val)⟩
      all_goals simp [alloc.sync.Arc.Insts.CoreCloneClone.clone, free, val, small, enough, accepts,
          tokio.sync.semaphore.Semaphore.try_acquire_many_owned, decision, check, V2.Inbox.admit,
          reserved, posts, post, core.result.Result.map_err, reply,
          Sender.send.closure_1.Insts.CoreOpsFunctionFnOnceTupleSendErrorQueuedSendError.call_once]
  · rename_i big
    simp at big
    have zero := Option.map_eq_none_iff.mp fits
    simp [zero, decision, check, V2.Inbox.admit, reserved, reply, posts, big]

theorem send (s : Port) (f : Frame) (n : Count) (seen : Posts Frame) :
    SenderFrame.send s f n seen =
      ok (reply f (decision s f (n.val + 56)), posts s f (n.val + 56) seen) := by
  unfold SenderFrame.send
  have cost : width = ok 56#usize := rfl
  simp [cost]
  simpa using transmit s f n 56#usize seen

theorem attempted (s : Port) (f : Frame) (n : Count) (seen : Posts Frame)
    (live : s.tx.closed = false) (room : reserved s.permits (n.val + 56) = true) :
    let permit := some (n.val + 56)
    let accepted := s.tx.accepts ⟨f, permit⟩
    SenderFrame.send s f n seen =
      ok (if accepted then .Ok () else .Err .Closed,
        seen ++ [(s.tx.key, f, permit, accepted)]) := by
  rw [send]
  cases q : s.tx.accepts ⟨f, some (n.val + 56)⟩ <;>
    simp [posts, reply, decision, V2.Inbox.admit, q, room, live]

open DetachProof

theorem closedRoute (s : Port) (k len : Std.U32) (v : delivery.Bytes) (o : delivery.Decode) (outgoing : Bool)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (part : delivery.Bytes) (cap : part.val.length ≤ 74) (seen : Posts Frame) :
    let f := DetachProof.closed k len v
    let total := charge 56 v.val.length
    let verdict := decision s f total
    ∃ n accepted tail after,
      n.val = V2.headerLen + v.val.length ∧
      SenderFrame.send s f n seen = ok (reply f verdict, posts s f total seen) ∧
      offered s.tx.key k len v (response verdict) o (script v o part) outgoing =
        DetachProof.observed s.tx.key k outgoing n accepted tail after ∧
      matchesDelivery k len v accepted tail (dispatch verdict (payloadBytes v) (o v.slice)) ∧
      (∀ last, tail = some last → SenderFrame.end s last (posts s f total seen) =
        ok (seen ++ [(s.tx.key,last,none,s.tx.accepts ⟨last,none⟩)])) := by
  intro f total verdict
  obtain ⟨n,accepted,tail,after,size,routed,matchesBody⟩ :=
    conforms s.tx.key k len v o outgoing verdict ch room part cap
  refine ⟨n,accepted,tail,after,size,?_,routed,matchesBody,?_⟩
  · rw [send,size]
    rfl
  intro last h
  have no : posts s f total seen = seen := by
    unfold posts
    split
    case isFalse => rfl
    case isTrue yes =>
      have ready := Bool.and_eq_true_iff.mp yes
      have noFull : verdict ≠ .full := by
        simp [verdict,decision,V2.Inbox.admit, Bool.eq_false_of_not_eq_true, ready.2,
          show s.tx.closed = false by simpa using ready.1]
        split <;> simp
      cases r : verdict <;> simp [matchesDelivery, dispatch, r, h] at matchesBody noFull
  rw [no,finish]

end InboxProof

namespace Pressure
open delivery DetachProof

def output (k len : Std.U32) (v : Bytes) : Frame :=
  ⟨⟨.Output, k, len⟩, v⟩

theorem earlier (k len : Std.U32) (v : Bytes) (o : Decode) (w : Oracle) :
    overflow_frame (output k len v) o encodeLoss w = ok (fallback k, w) := by
  rw [overflow_frame]
  erw [lost]
  simp [output, delivery.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    delivery.proto.frame.FrameType.read_discriminant, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]

def later (sendClose : Bool) : core.result.Result Unit delivery.Error :=
  if sendClose then .Ok ()
  else .Err (.Desync "cannot queue CLOSE after local loss; reconnect with fresh OPENs")

theorem refused (id : Std.Usize) (k len : Std.U32) (v : Bytes) (o : Decode) (w : Oracle) (sendClose : Bool)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max) :
    ∃ n : Std.Usize, n.val = V2.headerLen + v.val.length ∧
      ∀ full : Bool,
      delivery.route ⟨⟨k, some (.Open ⟨id, if full then .Full else .Closed⟩)⟩⟩
          ⟨none, sendClose⟩ (output k len v) ⟨none,none,none⟩ o encodeLoss w =
        ok (later sendClose, ⟨⟨k, some .Closing⟩⟩, ⟨some ((.Close,k,0#usize),10#usize),sendClose⟩,
          ⟨some (id, n), none, if full then some (id, fallback k) else none⟩, w) := by
  unfold V2.headerLen at *
  obtain ⟨n, sum, size⟩ := specResult
    (UScalar.add_spec (x := 10#usize) (y := alloc.vec.Vec.len v) (by scalar_tac))
  refine ⟨n, by simpa using size, ?_⟩
  intro full
  have fail := earlier k len v o w
  unfold output at fail
  cases full <;> cases sendClose <;>
    simp [delivery.route, output, ch, Slots.get, fail, delivery.core.option.Option.as_ref,
      delivery.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq, delivery.proto.frame.FrameType.read_discriminant,
      delivery.proto.frame.HEADER_LEN, sum, Sender.send, Sender.end, Slots.insert,
      delivery.core.option.Option.replace, lift, encode_frame, Outgoing.send, later,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      delivery.route.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
      core.convert.IntoFrom.into, delivery.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      Rendezvous.bytesRoundtrip, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> rfl

theorem recovery (id : Std.Usize) (k len : Std.U32) (v : Bytes) (o : Decode) (w : Oracle)
    (full queued : Bool) (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max) :
    let plan := refusedOutput k.val full queued
    ∃ (n : Std.Usize) (closing close : Std.U32) (tail : Option Frame) (result : core.result.Result Unit delivery.Error),
      n.val = V2.headerLen + v.val.length ∧
      delivery.route ⟨⟨k, some (.Open ⟨id, if full then .Full else .Closed⟩)⟩⟩
          ⟨none,queued⟩ (output k len v) ⟨none,none,none⟩ o encodeLoss w =
        ok (result, ⟨⟨closing,some .Closing⟩⟩, ⟨some ((.Close,close,0#usize),10#usize),queued⟩,
          ⟨some (id,n),none,tail.map (id,·)⟩,w) ∧
      closing.val = plan.closing ∧ close.val = plan.close ∧
      tail.map (fun f => payloadBytes f.payload) = plan.tail ∧
      (∀ f, tail = some f → f.header.frame_type = .Error ∧ f.header.channel = k) ∧
      (result = .Ok () ↔ plan.desync = false) := by
  obtain ⟨n,size,run⟩ := refused id k len v o w queued ch room
  refine ⟨n,k,k,if full then some (fallback k) else none,later queued,size,?_,rfl,rfl,?_,?_,?_⟩
  · cases full <;> exact run _
  · cases full
    · rfl
    · exact congrArg some (bytes loss small)
  · cases full <;> simp [fallback]
  · cases queued <;> simp [later,refusedOutput]

end Pressure

namespace InboxProof
open inbox DetachProof

theorem nonterminal (s : Port) (k len : Std.U32) (v : delivery.Bytes) (o : delivery.Decode)
    (w : delivery.Oracle) (sendClose : Bool) (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (seen : Posts Frame) (live : s.tx.closed = false)
    (no : reserved s.permits (charge 56 v.val.length) = false) :
    let f : delivery.Frame := ⟨⟨.Output, k, len⟩, v⟩
    let id := s.tx.key
    let after : delivery.Routes := ⟨⟨k, some .Closing⟩⟩
    let tail : delivery.Frame := ⟨⟨.Error, k, 74#u32⟩, slot⟩
    let post := (id, tail, none, s.tx.accepts ⟨tail,none⟩)
    ∃ n : Count, n.val = V2.headerLen + v.val.length ∧
      SenderFrame.send s f n seen = ok (.Err (.Full f),seen) ∧
      delivery.route ⟨⟨k,some (.Open ⟨id, .Full⟩)⟩⟩ ⟨none,sendClose⟩ f ⟨none,none,none⟩ o encodeLoss w =
        ok (Pressure.later sendClose, after, ⟨some ((.Close,k,0#usize),10#usize),sendClose⟩, ⟨some (id,n), none,some (id,tail)⟩, w) ∧
      SenderFrame.end s tail seen = ok (seen ++ [post]) ∧
      ∀ nextLen next, delivery.route after ⟨some ((.Close,k,0#usize),10#usize),sendClose⟩ (closed k nextLen next) ⟨none,none,none⟩ o encodeLoss w =
        ok (.Ok (),⟨⟨k,none⟩⟩,⟨some ((.Close,k,0#usize),10#usize),sendClose⟩,⟨none,none,none⟩,w) := by
  intro f id after tail post
  obtain ⟨n,h,r⟩ := Pressure.refused id k len v o w sendClose ch room
  refine ⟨n,h,?_,r true,finish _ _ _,?_⟩
  · rw [send,h]
    have denied : decision s f (charge 56 v.val.length) = .full := by
      simp [decision,live,V2.Inbox.admit,no]
    rw [← show charge 56 v.val.length = V2.headerLen + v.val.length + 56 from rfl,denied]
    simp [reply,posts,no]
  exact fun nextLen next => (ignored k nextLen next o w _ _ ch).1

end InboxProof

import ClientReply
open Aeneas Aeneas.Std Result client_step DetachProof
open V2.Detach V2.Inbox
namespace ClientReply

variable {H : Type} (h : Handler H) (d : core.default.Default H)

include h d

open InboxProof
theorem recovered (s : Attachment H) (port : Port) (k len : Std.U32) (v : delivery.Bytes)
    (o : delivery.Decode) (decode : client_step.Decode) (shell : Shell) (text : Option String)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (part : delivery.Bytes) (cap : part.val.length ≤ 74) (seen : inbox.Posts inbox.Frame) (outgoing : Bool)
    (recognized : V2.Detach.detached (payloadBytes v) (o v.slice) = some text)
    (live : port.tx.closed = false)
    (missing : reserved port.permits (charge 56 v.val.length) = false)
    (typed : ∀ p, payloadBytes p = (V2.Detach.ending (allowed text)).compact.toByteArray →
      decode.closed p = .ok (.Detached,allowed text)) :
    let original := DetachProof.closed k len v
    let id := port.tx.key
    let c : client_step.proto.message.Closed := ⟨.Detached,allowed text⟩
    ∃ n after f, n.val = V2.headerLen + v.val.length ∧
      inbox.SenderFrame.send port original n seen = ok (.Err (.Full original),seen) ∧
      offered id k len v .Full o (script v o part) outgoing =
        DetachProof.observed id k outgoing n none (some f) after ∧
      inbox.SenderFrame.end port f seen = ok (seen ++ [(id,f,none,port.tx.accepts ⟨f,none⟩)]) ∧
      f.header.channel = k ∧ f.header.frame_type = .Closed ∧
      f.header.length.val = (V2.Detach.ending (allowed text)).bytes ∧
      step h d s ⟨⟨.Closed,k,f.header.length⟩,f.payload⟩ decode shell =
        ok (ending s,[(.Closed c, retain s.state,s.session)],.Stop (.Closed c),shell) := by
  intro original id c
  obtain ⟨n,accepted,tail,after,size,sent,routed,shape,post⟩ :=
    closedRoute port k len v o outgoing ch room part cap seen
  have full : decision port original (charge 56 v.val.length) = .full := by
    simp [decision,live,V2.Inbox.admit,missing]
  simp only [show DetachProof.closed k len v = original from rfl, full, response, dispatch, recognized,
    matchesDelivery, posts, missing, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reply] at shape sent routed post
  obtain ⟨rfl,f,rfl,hk,tag,sz,_,body⟩ := shape
  refine ⟨n,after,f,size,sent,routed,post f rfl,hk,tag,sz,?_⟩
  exact (stop h d _ _ _ rfl .Detached _ (typed f.payload body) _).2

theorem lostEarlier (s : Attachment H) (port : Port) (k len : Std.U32) (v : delivery.Bytes)
    (o : delivery.Decode) (decode : client_step.Decode) (shell : Shell)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (w : delivery.Oracle) (seen : inbox.Posts inbox.Frame) (outgoing : Bool)
    (live : port.tx.closed = false)
    (missing : reserved port.permits (charge 56 v.val.length) = false)
    (typed : decode.error slot = .ok (none,.TooSlow,fullMessage)) :
    let original := Pressure.output k len v
    let id := port.tx.key
    let routes : delivery.Routes := ⟨⟨k,some .Closing⟩⟩
    let f := fallback k
    ∃ n, n.val = V2.headerLen + v.val.length ∧
      inbox.SenderFrame.send port original n seen = ok (.Err (.Full original),seen) ∧
      delivery.route ⟨⟨k,some (.Open ⟨id,.Full⟩)⟩⟩ ⟨none,outgoing⟩ original ⟨none,none,none⟩ o encodeLoss w =
        ok (Pressure.later outgoing, routes, ⟨some ((.Close,k,0#usize),10#usize),outgoing⟩, ⟨some (id,n), none,some (id,f)⟩, w) ∧
      inbox.SenderFrame.end port f seen = ok (seen ++ [(id,f,none,port.tx.accepts ⟨f,none⟩)]) ∧
      (∀ nextLen next, delivery.route routes ⟨some ((.Close,k,0#usize),10#usize),outgoing⟩ (DetachProof.closed k nextLen next) ⟨none,none,none⟩ o encodeLoss w =
        ok (.Ok (),⟨⟨k,none⟩⟩,⟨some ((.Close,k,0#usize),10#usize),outgoing⟩,⟨none,none,none⟩,w)) ∧
      f.header.channel = k ∧ f.header.frame_type = .Error ∧ f.header.length.val = 74 ∧
      step h d s ⟨⟨.Error,k,f.header.length⟩,f.payload⟩ decode shell =
        ok (ending s,[(.Ended ⟨none,.TooSlow,fullMessage⟩,retain s.state,s.session)],
          .Fresh,{shell with reopen := false}) := by
  intro original id routes f
  obtain ⟨n,size,sent,routed,post,ignored⟩ :=
    nonterminal port k len v o w outgoing ch room seen live missing
  refine ⟨n,size,sent,routed,post,ignored,rfl,rfl,rfl,?_⟩
  exact applied h d _ ⟨⟨.Error,k,74#u32⟩,slot⟩ _ rfl .TooSlow none _ typed shell

namespace Example

def full : Port := ⟨⟨1#usize,false,fun _ => true⟩,some 0⟩

def parse : client_step.Decode where
  resized _ := .error ""
  exited _ := .error ""
  gap _ := .error ""
  closed p := if payloadBytes p = (V2.Detach.ending none).compact.toByteArray
    then .ok (.Detached,none) else .error ""
  error p := if payloadBytes p = loss.compact.toByteArray
    then .ok (none,.TooSlow,fullMessage) else .error ""

def notice := encoded (V2.Detach.ending none)
  (by rw [sizes.1,Std.U32.max_eq]; decide +kernel)

def output : delivery.Bytes :=
  ⟨Slice.from [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,120#u8] (by scalar_tac)⟩

omit h d in
theorem responses (s : Attachment Unit) (shell : Shell) :
    let stepOne := fun f => step ⟨⟩ ⟨ok ()⟩ s f parse shell
    let c : client_step.proto.message.Closed := ⟨.Detached,none⟩
    ∃ n f after,
      offered 1#usize 1#u32 21#u32 notice .Full (fun _ => some ("detached",none))
          (codec none notice) true = DetachProof.observed 1#usize 1#u32 true n none (some f) after ∧
      stepOne ⟨⟨.Closed,1#u32,f.header.length⟩,f.payload⟩ =
        ok (ending s,[(.Closed c,retain s.state,s.session)],.Stop (.Closed c),shell) ∧
      inbox.SenderFrame.end full (fallback 1#u32) [] =
        ok [(1#usize,fallback 1#u32,none,true)] ∧
      stepOne ⟨⟨.Error,1#u32,74#u32⟩,slot⟩ =
        ok (ending s,[(.Ended ⟨none,.TooSlow,fullMessage⟩,retain s.state,s.session)],
          .Fresh,{shell with reopen := false}) := by
  have size : notice.val.length = 21 := (length _ _).trans sizes.1
  have valid : V2.Detach.detached (payloadBytes notice) (some ("detached",none)) = some none := by
    rw [← payload,notice,bytes]
    unfold V2.Detach.detached String.fromUTF8?
    rw [dite_eq_left (String.isValidUTF8 _)]
    rfl
  have allow : allowed none = none := by unfold allowed; split <;> rfl
  have empty (v : delivery.Bytes) : reserved full.permits (charge 56 v.val.length) = false := by
    simp [full,reserved,charge,V2.headerLen]
  obtain ⟨n,a,f,_,_,route,_,_,_,_,stop⟩ :=
    recovered ⟨⟩ ⟨ok ()⟩ s full 1#u32 21#u32 notice (fun _ => some ("detached",none))
      parse shell none (by decide) (by rw [size,V2.headerLen]; scalar_tac) notice (by omega) [] true valid
      rfl (empty notice) (by intro p hp; rw [allow] at hp ⊢; simp [parse,hp])
  obtain ⟨_,_,_,_,post,_,_,_,_,fresh⟩ :=
    lostEarlier ⟨⟩ ⟨ok ()⟩ s full 1#u32 9#u32 output (fun _ => none) parse shell
      (by decide) (by change 10 + 9 ≤ _; scalar_tac) ⟨[],[]⟩ [] true
      rfl (empty output) (by simp [parse,← payload,slot,bytes])
  rw [allow] at stop
  rw [script,show delivery.bytes notice.slice = payloadBytes notice from rfl,valid] at route
  exact ⟨n,f,a,route,stop,post,fresh⟩

end Example
end ClientReply

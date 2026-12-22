import V2.CloseOffer
import OutboxProof

open Aeneas Aeneas.Std Result
open V2.Client.CloseOffer V2.Detach
namespace WeakProof
open inbox InboxProof
abbrev Bytes := departure.Bytes
abbrev Out := WeakSender Bytes
abbrev Log := Posts Bytes

def choose {T : Type} (s : WeakSender T) (value : T) (total : Nat) :=
  attempt s.tx.isSome (s.tx.any (·.closed)) s.permits
    (s.tx.any fun tx => tx.accepts ⟨value,some total⟩) total

def observed {T : Type} (s : WeakSender T) (value : T) (total : Nat) (seen : Posts T) :=
  match s.tx with
  | some tx => posts ⟨tx,s.permits⟩ value total seen
  | none => seen

theorem upgraded {T : Type} (s : WeakSender T) (f : T) (n w : Std.Usize) (seen : Posts T) :
    s.send f n w seen = ok (reply f (choose s f (n.val + w.val)),observed s f (n.val + w.val) seen) := by
  cases alive : s.tx <;>
    simp [WeakSender.send,tokio.sync.mpsc.unbounded.WeakUnboundedSender.upgrade,alive,
      inbox.core.option.Option.ok_or,Aeneas.Std.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      alloc.sync.Arc.Insts.CoreCloneClone.clone,transmit,observed,choose,attempt,decision,reply]

def empty : Slice Std.U8 := (Std.Array.empty Std.U8).to_slice

theorem encoded (k : Std.U32) :
    ∃ b, proto.frame.encode_frame Writer.twin .Close k empty = ok b ∧
      b.val.map U8.bv = packet k.bv ∧ b.val.length = 10 := by
  obtain ⟨b,run,wire⟩ := Writer.plain .Close k empty (by simp [empty];scalar_tac) (by simp [empty])
  have same : b.val.map U8.bv = packet k.bv := by
    change b.val.map U8.bv = packet k.bv ++ [] at wire
    simpa using wire
  have count := congrArg List.length same
  exact ⟨b,run,same,by simpa [packet,V2.headerLength,V2.headerLen] using count⟩

def send (s : Out) (b : Bytes) (seen : Log) := do
  let width ← wire_width
  s.send b 10#usize width seen

theorem charged (s : Out) (b : Bytes) (seen : Log) :
    send s b seen = ok (reply b (choose s b 50),observed s b 50 seen) := by
  simp [send,OutboxProof.dimensions.1,upgraded]

def admitted (s : Out) (b : Bytes) :=
  match choose s b 50 with | .admitted => true | _ => false

theorem accepted (s : Out) (b : Bytes) :
    admitted s b ↔ ∃ tx, s.tx = some tx ∧ tx.closed = false ∧ V2.Inbox.reserved s.permits 50 ∧
      tx.accepts ⟨b,some 50⟩ := by
  have yes : admitted s b ↔ choose s b 50 = .admitted := by
    unfold admitted;cases choose s b 50 <;> simp
  rw [yes,choose,V2.Client.CloseOffer.attempted]
  cases alive : s.tx <;> simp

def frame (v : Offer) (k : Std.U32) :=
  match v with
  | .full => some (DetachProof.fallback k)
  | _ => none

theorem close (weak : Out) (sent : Log) (s : InboxProof.Port) (seen : Posts inbox.Frame)
    (k len : Std.U32) (v : delivery.Bytes) (o : delivery.Decode) (w : delivery.Oracle)
    (ch : k ≠ 0#u32) (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (lost : decision s (Pressure.output k len v) (V2.Inbox.charge 56 v.val.length) ≠ .admitted) :
    let original := Pressure.output k len v
    let total := V2.Inbox.charge 56 v.val.length
    let verdict := decision s original total
    let id := s.tx.key
    let posted := posts s original total seen
    ∃ (n : Std.Usize) (b : Bytes),
      let okClose := admitted weak b
      n.val = V2.headerLen + v.val.length ∧
      SenderFrame.send s original n seen = ok (reply original verdict,posted) ∧
      delivery.route ⟨⟨k,some (.Open ⟨id,DetachProof.response verdict⟩)⟩⟩ ⟨none,okClose⟩
          original ⟨none,none,none⟩ o DetachProof.encodeLoss w =
        ok (Pressure.later okClose,⟨⟨k,some .Closing⟩⟩,⟨some ((.Close,k,0#usize),10#usize),okClose⟩,
          ⟨some (id,n),none,(frame verdict k).map (id,·)⟩,w) ∧
      (∀ f, frame verdict k = some f →
         SenderFrame.end s f posted = ok (posted ++ [(id,f,none,s.tx.accepts ⟨f,none⟩)])) ∧
      proto.frame.encode_frame Writer.twin .Close k empty = ok b ∧
      b.val.map U8.bv = packet k.bv ∧ b.val.length = 10 ∧
      send weak b sent = ok (reply b (choose weak b 50),observed weak b 50 sent) := by
  intro original total verdict id posted
  obtain ⟨b,pack,bytes,size⟩ := encoded k
  obtain ⟨n,amount,run⟩ := Pressure.refused id k len v o w (admitted weak b) ch room
  refine ⟨n,b,amount,?_,?_,fun f _ => finish _ _ _,pack,bytes,size,charged weak b sent⟩
  · rw [InboxProof.send,amount]
    rfl
  · change verdict ≠ .admitted at lost
    cases v : verdict with
    | admitted => exact False.elim (lost v)
    | full => exact run true
    | closed => exact run false

theorem result (s : Out) (b : Bytes) (seen : Log) :
    Pressure.later (admitted s b) = .Ok () ↔
      ∃ log, send s b seen = ok (.Ok (),log) := by
  rw [charged]
  unfold admitted
  cases choose s b 50 <;> simp [Pressure.later,reply]

end WeakProof

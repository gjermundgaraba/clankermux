import InstanceProof
import ChannelInstall

open Aeneas Aeneas.Std Result
open V2.Instances V2.Channels
open OpenProof

namespace InstanceProof

def replaySafe (i : Instance) (limit : Std.Usize) (packet : entry.opening.Task)
    (c k : Std.Usize) (s : entry.stream.Stream) (xs : List Std.U8) (ms : List Recorded) :=
  ∀ batches, Finality.Legal xs ms →
    Finality.Replay c k s xs ms ⟨packet.cursor, limit, packet.channel⟩ batches →
    Interleave i batches.flatten (batches.flatten.filterMap (InstanceProof.packet i.epoch)) ∧
      ∀ prior seen, Interleave i batches.flatten seen → Checked i packet.channel prior batches.flatten seen

def retaining (i : Instance) (s : entry.pages.Session) (t : entry.activation.Task)
    (proposal : Option entry.proto.message.StreamCursor) :=
  ∀ {old}, s.body = .Live old → ∀ {c k ys ns}, Reachable c k ys ns old.stream →
  ∀ (later : entry.pages.Session), later.id = s.id → Pages.Valid later →
  ∀ {l xs ms}, later.body = .Live l → Reconnect.Grows old.stream ys ns l.stream xs ms →
    let initial : entry.opening.Task := ⟨t.channel, t.cursor, none⟩
    let h := StreamProof.history xs ms
    match h.bootstrap (h.minimumTail c.val k.val) (proposal.map cursor) with
    | .snapshot _ => initial.start later proposal = ok (false, initial)
    | .resume selected => ∃ pos info packet,
        proposal = some pos ∧ cursor pos = selected ∧
        info.id = s.id ∧ Pages.project info = (Pages.full later).view false ∧
        initial.start later proposal = ok (true, packet) ∧
        packet.cursor = pos ∧ packet.channel = t.channel ∧
        packet.packet = some (.Attached, t.channel, ⟨pos.offset, pos.marker, info.cols, info.rows, info, none⟩) ∧
        replaySafe i t.max_frame packet c k l.stream xs ms

theorem continueLive {site n p a t q proposal task}
    (issued : Slots.Started site n p a t q proposal task) (epoch : Epoch) :
    retaining ⟨epoch, site.ch.bv, n⟩ t.actual task proposal := by
  intro old previous c k ys ns first later identity current l xs ms live growth start h
  have chosen := resumeLater t.valid q site.inc issued.offered live current previous first growth start
  dsimp only at chosen
  split
  · rename_i selection
    rw [selection] at chosen
    exact chosen
  · rename_i selection
    rw [selection] at chosen
    obtain ⟨pos, info, offered, selected, view, sent⟩ := chosen
    have id : info.id = t.actual.id := (congrArg V2.Session.id view).trans identity
    refine ⟨pos, info, _, offered, selected, id, view, sent, rfl, rfl, rfl, ?_⟩
    intro batches legal chain
    have history := (Reconnect.growth first (Reconnect.endReady first) growth).1
    obtain ⟨fs, visible, _⟩ := Finality.replayFinality history legal chain
    exact ⟨by rw [← issued.channel]; exact present epoch visible,
      segment history legal chain _ (congrArg (·.bv) issued.channel)⟩

end InstanceProof

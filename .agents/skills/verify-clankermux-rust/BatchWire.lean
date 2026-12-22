import Writer
import WriterProof

open Aeneas Aeneas.Std Result StreamProof

namespace BatchWire

theorem ready {c k : Std.Usize} {xs ms} {atCursor : entry.proto.message.StreamCursor}
    (aligned : (history xs ms).Genuine (cursor atCursor))
    (kept : (cursor atCursor).covers ((history xs ms).minimumTail c.val k.val)) :
    Ready c k xs ms atCursor.offset.val atCursor.marker.val := by
  simp only [V2.Cursor.covers, Bool.and_eq_true, decide_eq_true_eq, history, V2.History.minimumTail,
    List.length_map, List.countP_map] at kept
  exact ⟨genuine.mp aligned, kept.1, kept.2⟩

def Offered (limit : Nat) (f : Writer.Bytes) : Prop :=
  ∀ (w : writer.Writer), w.max_frame.val = limit → w.queued.val ≤ V2.Writer.highWater →
    ∀ rx, ∃ accepted t, w.send f false rx WriterProof.blank = ok (accepted, t) ∧
      WriterProof.observed w.queued.val false accepted t =
        V2.Writer.send limit w.queued.val false (core.result.Result.ok? rx) (WriterProof.bytes f) ∧
      t.attempt = some ⟨f, false⟩

theorem offer (limit : Nat) (f : Writer.Bytes) (cap : limit ≤ 1048576)
    (fits : f.val.length ≤ 10 + limit) : Offered limit f := by
  intro w width low rx
  have max : 1048576 + 10 + V2.Writer.highWater ≤ Std.Usize.max := by
    unfold V2.Writer.highWater; clear * -; scalar_tac
  have upper : V2.Writer.highWater + 4 * 1048576 ≤ Std.Usize.max := by
    unfold V2.Writer.highWater; clear * -; scalar_tac
  obtain ⟨accepted, t, call, observed, _, _, attempt⟩ :=
    WriterProof.offer w f false rx (by omega) (by omega)
  exact ⟨accepted, t, call, width ▸ observed, attempt⟩

def Linked (ch : Std.U32) (limit : Nat) (frame : entry.Trace) (e : V2.StreamEvent) : Prop :=
  match frame with
  | .Json .. => event ch frame = some e
  | .Output c offset left right =>
    c = ch ∧ ∃ bytes h body,
      proto.frame.encode_output_frame Writer.twin c offset left.slice right.slice = ok bytes ∧
      V2.parseFrame (bytes.val.map U8.bv) limit = .ok (h, body) ∧
      h.kind = .output ∧ h.channel = ch.bv ∧
      V2.parseOutput body = some (offset.bv, (left.val ++ right.val).map U8.bv) ∧
      (V2.parseOutput body).map (fun p => V2.StreamEvent.output p.1.toNat
        (p.2.map UInt8.ofBitVec)) = some e ∧ Offered limit bytes ∧
      Writer.Packet bytes h body limit ∧ body = V2.offsetBytes offset.bv ++ (left.val ++ right.val).map U8.bv

theorem outputs {ch limit start stop events} (frames : List entry.Trace)
    (same : frames.map (event ch) = events.map some)
    (tracked : V2.track limit start events = some stop)
    (cap : limit ≤ 1048576) :
    List.Forall₂ (Linked ch limit) frames events := by
  induction frames generalizing start events with
  | nil => simp at same; subst events; exact .nil
  | cons frame rest ih =>
    cases events with
    | nil => simp at same
    | cons e tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      refine .cons ?_ ?_
      · cases frame with
        | Json _ _ _ => exact same.1
        | Output c offset left right =>
          have eq := same.1
          simp only [event] at eq
          split at eq
          · rename_i channel
            subst c
            cases Option.some.inj eq
            simp only [V2.track] at tracked
            split at tracked
            · rename_i legal
              have room : 8 + (left.val.length + right.val.length) ≤ limit := by
                simpa [Nat.add_comm 8] using legal.2.2
              have bound := (room.trans cap).trans (show 1048576 ≤ Std.U32.max by scalar_tac)
              have fits : 10 + (8 + (left.val.length + right.val.length)) ≤ Std.Usize.max := by
                have max : 10 + 1048576 ≤ Std.Usize.max := by clear * -; scalar_tac
                omega
              obtain ⟨bytes, h, body, encoded, parsed, tag, slot, payload, packet, shape⟩ :=
                Writer.roundTrip ch offset left.slice right.slice fits bound limit room
              refine ⟨rfl, _, _, _, encoded, parsed, tag, slot, payload, ?_, offer limit _ cap ?_, packet, shape⟩
              · rw [payload, Option.map_some, List.map_map]; rfl
              · have len := congrArg List.length packet.wire
                rw [List.length_map, List.length_append, V2.headerLength] at len
                rw [len]; exact Nat.add_le_add_left packet.fits _
            · contradiction
          · contradiction
      · cases e <;> simp only [V2.track] at tracked <;> split at tracked <;>
          first | exact ih same.2 tracked | contradiction

end BatchWire

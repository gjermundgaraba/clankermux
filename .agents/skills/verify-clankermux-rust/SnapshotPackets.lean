import Captured
import BatchWire

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer SnapshotTransferProof

namespace BatchWire

def encoded (ch : Std.U32) (f : transfer.Frame) : Prop :=
  ∃ (tag : proto.frame.FrameType) (body : Slice Std.U8), ∃ bytes h,
    SnapshotTransferProof.project ch (.inl f) = some (match tag with
      | .SnapshotReady => .ready
      | .SnapshotEnd => .done
      | _ => .snapshot (octets body.val)) ∧
    (tag = .Snapshot ∨ (tag = .SnapshotReady ∨ tag = .SnapshotEnd) ∧ body.val = []) ∧
    proto.frame.encode_frame Writer.twin tag ch body = ok bytes ∧
    V2.parseFrame (bytes.val.map U8.bv) 1048576 = .ok (h, body.val.map U8.bv) ∧
    h.kind = kind tag ∧ h.channel = ch.bv ∧ Offered 1048576 bytes

private theorem plain (ch : Std.U32) (t : proto.frame.FrameType) (s : Slice Std.U8)
    (fits : s.val.length ≤ 1048576) :
    ∃ bytes h, proto.frame.encode_frame Writer.twin t ch s = ok bytes ∧
      V2.parseFrame (bytes.val.map U8.bv) 1048576 = .ok (h, s.val.map U8.bv) ∧
      h.kind = kind t ∧ h.channel = ch.bv ∧ Offered 1048576 bytes := by
  obtain ⟨v, call, wire⟩ := Writer.plain t ch s (by scalar_tac) (by scalar_tac)
  let body := s.val.map U8.bv
  have size : (BitVec.ofNat 32 body.length).toNat = body.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    simp only [body, List.length_map]; omega
  have bound : body.length ≤ 1048576 := by simpa [body]
  refine ⟨v, ⟨kind t, ch.bv, BitVec.ofNat 32 body.length⟩, call, ?_, rfl, rfl, ?_⟩
  · rw [wire]; exact V2.frameRoundTrip _ body _ (size.le.trans bound) size
  · apply offer _ _ (by decide)
    have count := congrArg List.length wire
    simp only [Writer.packet, List.length_map, List.length_append, V2.headerLength, V2.headerLen] at count
    omega

private theorem chunk (ch : Std.U32) (s : Slice Std.U8) (fits : s.val.length ≤ 1048576) :
    encoded ch (packet .Snapshot ch s) := by
  obtain ⟨v, h, call⟩ := plain ch .Snapshot s fits
  refine ⟨.Snapshot, s, v, h, ?_, .inl rfl, call⟩
  simp [SnapshotTransferProof.project, packet]; rfl

theorem transfer {t : transfer.Task} {x r} (initial : WriterServeProof.ReadyPrefix t x r)
    (width : t.max_frame = 1048576#usize) (tail : Slice Std.U8)
    (fits : tail.val.length ≤ 1048576) :
    ∀ f ∈ t.writer.val ++ emitted t.channel tail true, encoded t.channel f := by
  obtain ⟨pieces, trace, _, chunks, _, bounds, frames⟩ := initial
  simp only [startFrames, List.cons.injEq, List.append_cancel_right_eq] at frames
  have eq : pieces.map (fun s => octets s.val) = chunks := by
    exact List.map_injective_iff.mpr (show Function.Injective Frame.snapshot from fun _ _ => Frame.snapshot.inj) (by simpa [Function.comp_def] using frames.2)
  subst chunks
  rw [width] at bounds
  intro f mem
  simp only [trace, emitted, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    ↓reduceIte] at mem
  rcases mem with ((⟨s, member, rfl⟩ | rfl) | (rfl | rfl))
  · exact chunk _ _ (by simpa [octets] using (bounds _ (List.mem_map_of_mem member)).2)
  · obtain ⟨v, h, call⟩ := plain t.channel .SnapshotReady emptyBytes (by decide)
    exact ⟨.SnapshotReady, emptyBytes, v, h, by simp [SnapshotTransferProof.project, packet, emptyBytes]; rfl,
      .inr ⟨.inl rfl, rfl⟩, call⟩
  · exact chunk _ _ fits
  · obtain ⟨v, h, call⟩ := plain t.channel .SnapshotEnd emptyBytes (by decide)
    exact ⟨.SnapshotEnd, emptyBytes, v, h, by simp [SnapshotTransferProof.project, packet, emptyBytes]; rfl,
      .inr ⟨.inr rfl, rfl⟩, call⟩

end BatchWire

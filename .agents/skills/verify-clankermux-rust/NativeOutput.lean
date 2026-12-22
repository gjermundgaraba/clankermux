import NativeBatch
import Decode

open Aeneas Aeneas.Std Result

namespace NativeBatch

theorem output {ch c off left right e} (limit : Std.U64)
    (linked : BatchWire.Linked ch limit.val (.Output c off left right) e) :
    ∃ bytes, proto.frame.encode_output_frame Writer.twin ch off left.slice right.slice = ok bytes ∧
      BatchWire.Offered limit.val bytes ∧
      ∀ d tail, Decode.Related d (bytes.val.map U8.bv ++ tail) →
        ∃ n payload rest,
          d.next_frame limit = ok (.Ok (some (⟨.Output, ch, n⟩, payload)), rest) ∧
          Decode.Related rest tail ∧
          ∀ p, Received ch limit.val p (.Output c off left right) ⟨⟨.Output, ch, n⟩, payload⟩ := by
  obtain ⟨rfl, bytes, h, body, encoded, _, tag, channel, _, _, offered, packet, shape⟩ := linked
  refine ⟨bytes, encoded, offered, ?_⟩
  intro d tail buffered
  rw [packet.wire] at buffered
  have fits := packet.size.le.trans packet.fits
  have bound : d.pos.val + (10 + body.length + tail.length) ≤ Std.Usize.max := by
    obtain ⟨us, buf, eq⟩ := buffered
    have len := congrArg List.length eq
    rw [List.length_map, ← buf.2, unread, List.length_drop, List.length_append, List.length_append,
      V2.headerLength, V2.headerLen] at len
    rw [← len, Nat.add_sub_of_le buf.1]
    scalar_tac
  have room : Decode.FitsPoll d.pos.val (V2.encodeHeader h ++ body ++ tail) limit.val := by
    refine ⟨by scalar_tac, ?_⟩
    rw [List.append_assoc, V2.headerRoundTrip, ite_eq_right (Nat.not_lt.mpr fits)]
    simp only [packet.size]
    scalar_tac
  obtain ⟨r, rest, step, result, _, suffix⟩ := Decode.pollStep buffered limit room
  obtain ⟨full, after⟩ := V2.Decoder.complete h body tail limit.val fits packet.size
  rw [full] at result
  rw [result, after] at suffix
  match r with
  | .Err _ | .Ok none => contradiction
  | .Ok (some (⟨t, k, n⟩, v)) =>
    obtain ⟨header, data⟩ := V2.Decoder.Observation.frame.inj result
    have output : t = .Output := by
      have typed : kind t = .output := (congrArg V2.Header.kind header).trans tag
      rw [← frameTypeKind t, typed]; rfl
    have same : k = c := by
      have eq : k.bv = c.bv := (congrArg V2.Header.channel header).trans channel
      exact congrArg UScalar.mk eq
    have size : n.val = body.length := by
      rw [← packet.size, ← header]; rfl
    subst t k
    refine ⟨n, v, rest, step, suffix, ?_⟩
    intro p
    have len : v.val.length = body.length := by simpa using congrArg List.length data
    exact ⟨rfl, size.trans len.symm, len.le.trans packet.fits, rfl, data.trans shape⟩

end NativeBatch

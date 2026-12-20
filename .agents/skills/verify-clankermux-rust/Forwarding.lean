import Forward
import Output

open Aeneas Aeneas.Std Result
namespace proto

theorem outputArguments (encode : EncodeParts) (channel : Std.U32) (offset : Std.U64)
    (first second : Slice Std.U8) :
    frame.encode_output_frame encode channel offset first second =
      encode .Output channel
        (Slice.from [(core.num.U64.to_le_bytes offset).to_slice, first, second] (by scalar_tac)) := by
  simp [frame.encode_output_frame, lift]
  apply congrArg
  apply Slice.ext
  simp

theorem plainArguments (encode : EncodeParts) (t : frame.FrameType) (channel : Std.U32)
    (body : Slice Std.U8) :
    frame.encode_frame encode t channel body =
      encode t channel (Slice.from [body] (by scalar_tac)) := by
  simp [frame.encode_frame, lift]
  apply congrArg
  apply Slice.ext
  simp

def projected (t : frame.FrameType) (channel : Std.U32) (parts : Slice (Slice Std.U8)) :=
  (kind t, channel.bv, parts.val.map fun s => s.val.map U8.bv)

theorem outputCall (channel : Std.U32) (offset : Std.U64)
    (first second : Slice Std.U8) :
    ∃ t ch parts, (∀ encode, frame.encode_output_frame encode channel offset first second = encode t ch parts) ∧
      projected t ch parts =
        (.output, channel.bv, [V2.offsetBytes offset.bv, first.val.map U8.bv, second.val.map U8.bv]) := by
  refine ⟨_, _, _, fun encode => outputArguments encode _ _ _ _, ?_⟩
  change (kind .Output, channel.bv, [(core.num.U64.to_le_bytes offset).to_slice.val.map U8.bv,
    first.val.map U8.bv, second.val.map U8.bv]) = _
  have e : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  simp [kind, core.num.U64.to_le_bytes, List.map_map, e, writeOffset]

theorem plainCall (t : frame.FrameType) (channel : Std.U32)
    (body : Slice Std.U8) :
    ∃ k ch parts, (∀ encode, frame.encode_frame encode t channel body = encode k ch parts) ∧
      projected k ch parts = (kind t, channel.bv, [body.val.map U8.bv]) := by
  exact ⟨_, _, _, fun encode => plainArguments encode t channel body, rfl⟩
end proto

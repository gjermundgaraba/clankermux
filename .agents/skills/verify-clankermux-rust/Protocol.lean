import Wire.Funs
open Aeneas Aeneas.Std Result proto.frame

theorem listedTags (t : FrameType) : t ∈ FrameType.ALL.val ∧ FrameType.ALL.val.length = 19 := by
  cases t <;> simp [FrameType.ALL]

theorem listedKinds : FrameType.ALL.val.map kind = V2.FrameKind.all := by
  simp [FrameType.ALL, kind, V2.FrameKind.all]

theorem frameDirection (t : FrameType) : t.is_server = ok ((kind t).direction == .server) := by
  cases t <;> simp [FrameType.is_server, kind, V2.FrameKind.direction, lift, UScalar.cast] <;>
    decide +kernel

def channelKind : V2.ChannelKind → ChannelKind
  | .control => .Control
  | .attachment => .Attachment
  | .either => .Either

theorem frameChannel (t : FrameType) (c : Std.U32) :
    t.channel_kind = ok (channelKind (kind t).channelKind) ∧
    t.allowed_on c = ok ((kind t).allowedOn c.bv) := by
  cases t <;> simp [FrameType.allowed_on, FrameType.channel_kind, kind, channelKind,
    V2.FrameKind.allowedOn, V2.FrameKind.channelKind] <;> try rfl
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp
    exact ⟨congrArg U32.bv, congrArg (@UScalar.mk UScalarTy.U32)⟩

def payloadFormat : V2.PayloadKind → Payload
  | .json => .Json
  | .raw => .Raw
  | .empty => .Empty

theorem frameEncoding (t : FrameType) :
    t.payload = ok (payloadFormat (kind t).payloadKind) ∧
    t.is_json = ok ((kind t).payloadKind == .json) := by
  cases t <;> simp [FrameType.payload, payloadFormat, FrameType.is_json, kind,
    V2.FrameKind.payloadKind, Payload.Insts.CoreCmpPartialEqPayload.eq, Payload.read_discriminant]

theorem encodeHeader (t : FrameType) (channel length : Std.U32) :
    encode_header t channel length = ok (.from
      ([tag t, 0#u8] ++
        channel.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) ++
        length.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))
      (by simp [BitVec.toLEBytes_length])) := by
  simp [encode_header, tag, UScalar.cast, lift, Array.update, Array.repeat, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.slice.index.Slice.index_mut,
    core.slice.Slice.copy_from_slice, core.num.U32.to_le_bytes,
    Slice.len, BitVec.toLEBytes, List.setSlice!, Array.from_slice]

def leWord (xs : List Std.U8) : Std.U32 :=
  ⟨(BitVec.fromLEBytes (xs.map U8.bv)).setWidth 32⟩

def expectedHeader (bytes : Std.Array Std.U8 (10#usize)) (maxFrame : Std.U64) :
    core.result.Result Header FrameError :=
  let tag := bytes.val[0]!
  match tagType tag with
  | none => .Err (.UnknownType tag)
  | some t =>
    let channel := leWord ((bytes.val.drop 2).take 4)
    let length := leWord (bytes.val.drop 6)
    if length.val > maxFrame.val then .Err (.TooLong length maxFrame)
    else .Ok ⟨t, channel, length⟩

theorem parseHeader (bytes : Std.Array Std.U8 (10#usize)) (maxFrame : Std.U64) :
    parse_header bytes maxFrame = ok (expectedHeader bytes maxFrame) := by
  obtain ⟨_ | ⟨tag, _⟩⟩ := bytes
  casesm* Data.ListN.ListN _ _
  simp only [parse_header, Std.Array.index_usize, Std.Array.getElem?_Usize_eq]
  cases ht : tagType tag <;>
    simp [expectedHeader, Std.Array.val, Data.ListN.ListN.toList, joinedLookup, ht,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, apply_ite ok]
  rfl

def headerView (h : Header) : V2.Header := ⟨kind h.frame_type, h.channel.bv, h.length.bv⟩

def errorView : FrameError → V2.FrameError
  | .Short => .short
  | .UnknownType b => .unknownType b.bv
  | .TooLong length limit => .tooLong length.bv limit.val
  | .LengthMismatch length actual => .lengthMismatch length.bv actual.val

def view {α β : Type} (f : α → β) : core.result.Result α FrameError → Except V2.FrameError β
  | .Err e => .error (errorView e)
  | .Ok x => .ok (f x)

theorem writeWord (x : BitVec 32) : x.toLEBytes = V2.wordBytes x := by
  simp [BitVec.toLEBytes, V2.wordBytes]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp [BitVec.getElem_extractLsb', BitVec.getLsbD_ushiftRight, ← Nat.add_assoc,
      show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 16 + i < 24 by omega]

theorem encodeHeaderV2 (t : FrameType) (channel length : Std.U32) :
    ∃ bytes, encode_header t channel length = ok bytes ∧
      bytes.val.map U8.bv = V2.encodeHeader (headerView ⟨t, channel, length⟩) := by
  refine ⟨_, encodeHeader t channel length, ?_⟩
  have e : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  simp [List.map_map, e, V2.encodeHeader, headerView, discriminant, writeWord]

theorem readWord (a b c d : Std.U8) :
    (leWord [a, b, c, d]).bv = d.bv ++ c.bv ++ b.bv ++ a.bv := by
  change (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]).setWidth 32 = _
  rw [← V2.bytesRoundTrip, ← writeWord, BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

theorem headerMeaning (a : Std.Array Std.U8 10#usize) (tail : V2.WireBytes) (m : Std.U64) :
    view headerView (expectedHeader a m) = V2.parseHeader (a.val.map U8.bv ++ tail) m.val := by
  obtain ⟨_ | ⟨tag, _⟩⟩ := a
  casesm* Data.ListN.ListN _ _
  cases ht : V2.decodeTag tag.bv <;>
    simp [expectedHeader, Std.Array.val, Data.ListN.ListN.toList, tagType, ht, V2.parseHeader]
  · rfl
  rw [apply_ite (view headerView)]
  have value (a b c d : Std.U8) : (leWord [a, b, c, d]).val = (d.bv ++ c.bv ++ b.bv ++ a.bv).toNat :=
    congrArg BitVec.toNat (readWord a b c d)
  simp [value, view, errorView, headerView, kindFrameType, readWord]

theorem parseHeaderV2 (a : Std.Array Std.U8 10#usize) (m : Std.U64) :
    ∃ r, parse_header a m = ok r ∧ view headerView r = V2.parseHeader (a.val.map U8.bv) m.val := by
  exact ⟨_, parseHeader a m, by simpa using headerMeaning a [] m⟩

private theorem leWordBytes (x : Std.U32) :
    leWord (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) = x := by
  unfold leWord
  rw [List.map_map]
  have e : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  rw [e, List.map_id]
  rw [BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

theorem headerRoundTrip (t : FrameType) (channel length : Std.U32) (m : Std.U64) :
    Std.bind (encode_header t channel length) (fun h => parse_header h m) = ok
      (if length.val > m.val then .Err (.TooLong length m) else .Ok ⟨t, channel, length⟩) := by
  rw [encodeHeader, bind_ok, parseHeader]
  simp [expectedHeader, lookupTag, BitVec.toLEBytes_length]
  rw [leWordBytes, leWordBytes]

private theorem splitPrefix {n : Std.Usize} {message : Slice Std.U8}
    {head : Std.Array Std.U8 n} {tail : Slice Std.U8} (h : message.val = head.val ++ tail.val) :
    core.slice.Slice.split_at_checked message n = ok (some (head.to_slice, tail)) := by
  have bound : n.val ≤ message.length := by simp [h]
  simp [core.slice.Slice.split_at_checked, core.slice.Slice.split_at, bound]
  constructor <;> apply Slice.ext <;> simp [h]

private theorem shortFrame (message : Slice Std.U8) (limit : Std.U64) (h : message.length < 10) :
    parse_frame message limit = ok (.Err .Short) := by
  simp [parse_frame, HEADER_LEN, core.slice.Slice.split_at_checked, not_le.mpr h,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def frameResult (r : core.result.Result Header FrameError) (payload : Slice Std.U8) :
    core.result.Result (Header × Slice Std.U8) FrameError :=
  match r with
  | .Err e => .Err e
  | .Ok hdr =>
    if hdr.length.val = payload.length then .Ok (hdr, payload)
    else .Err (.LengthMismatch hdr.length payload.len)

theorem headerCopy (a : Std.Array Std.U8 10#usize) :
    core.array.TryFromSharedArraySlice.try_from 10#usize a.to_slice = ok (.Ok a) := by
  simp [core.array.TryFromSharedArraySlice.try_from]

private theorem framePayload (message : Slice Std.U8) (limit : Std.U64) (head : Std.Array Std.U8 10#usize)
    (payload : Slice Std.U8) (h : message.val = head.val ++ payload.val) :
    parse_frame message limit = ok (frameResult (expectedHeader head limit) payload) := by
  simp [parse_frame, HEADER_LEN, splitPrefix h, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, headerCopy, core.result.Result.unwrap, parseHeader]
  cases expectedHeader head limit <;> simp [frameResult, lift, apply_ite Result.ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem shortOutput (payload : Slice Std.U8) (h : payload.length < 8) :
    parse_output payload = ok none := by
  simp [parse_output, OUTPUT_OFFSET_LEN, core.slice.Slice.split_at_checked, not_le.mpr h,
    proto.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

private theorem outputPayload (payload : Slice Std.U8) (offset : Std.Array Std.U8 8#usize)
    (bytes : Slice Std.U8) (h : payload.val = offset.val ++ bytes.val) :
    parse_output payload = ok (some
      (⟨(BitVec.fromLEBytes (offset.val.map Std.U8.bv)).cast (by simp)⟩, bytes)) := by
  have copy : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 offset.to_slice =
      ok (.Ok offset) := by
    simp [core.array.TryFromArrayCopySlice.try_from]
  simp [parse_output, OUTPUT_OFFSET_LEN, splitPrefix h,
    proto.core.option.Option.Insts.CoreOpsTry_traitTry.branch, copy, core.result.Result.unwrap,
    lift, core.num.U64.from_le_bytes]

theorem parseFrame (message : Slice Std.U8) (limit : Std.U64) :
    parse_frame message limit = ok (
      if h : message.length < 10 then .Err .Short
      else
        let head := Std.Array.from (n := 10#usize) (message.val.take 10)
          (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt h)])
        frameResult (expectedHeader head limit) (message.drop 10#usize)) := by
  split
  · exact shortFrame message limit (by assumption)
  · apply framePayload
    simp [Slice.drop]

def frameView (frame : Header × Slice Std.U8) := (headerView frame.1, frame.2.val.map U8.bv)

theorem parseFrameV2 (bytes : Slice Std.U8) (m : Std.U64) :
    ∃ r, parse_frame bytes m = ok r ∧
      view frameView r = V2.parseFrame (bytes.val.map U8.bv) m.val := by
  refine ⟨_, parseFrame bytes m, ?_⟩
  unfold V2.parseFrame
  split
  · rw [V2.shortHeader _ _ (by simp; assumption)]
    rfl
  · rename_i long
    let a := Std.Array.from (n := 10#usize) (bytes.val.take 10)
      (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt long)])
    let payload := bytes.drop 10#usize
    have parts : bytes.val.map U8.bv = a.val.map U8.bv ++ payload.val.map U8.bv := by
      simp [a, payload, Slice.drop]
    have size : (a.val.map U8.bv).length = 10 := by simp
    have drop := List.drop_left (l₁ := a.val.map U8.bv) (l₂ := payload.val.map U8.bv)
    rw [size] at drop
    rw [parts, ← headerMeaning, drop]
    change view frameView (frameResult (expectedHeader a m) payload) = _
    cases expectedHeader a m with
    | Err e => rfl
    | Ok h =>
      change view frameView (frameResult (.Ok h) payload) =
        (if h.length.val = (payload.val.map U8.bv).length
          then Except.ok (headerView h, payload.val.map U8.bv)
          else Except.error (V2.FrameError.lengthMismatch h.length.bv (payload.val.map U8.bv).length))
      rw [List.length_map, frameResult]
      split <;> rfl

theorem parseOutput (payload : Slice Std.U8) :
    parse_output payload = ok (
      if h : payload.length < 8 then none
      else
        let offset := Std.Array.from (n := 8#usize) (payload.val.take 8)
          (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt h)])
        some (⟨(BitVec.fromLEBytes (offset.val.map Std.U8.bv)).cast (by simp)⟩, payload.drop 8#usize)) := by
  split
  · exact shortOutput payload (by assumption)
  · apply outputPayload
    simp [Slice.drop]

theorem outputExample :
    let payload := Slice.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 65#u8] (by scalar_tac)
    let head := Std.Array.from (n := 10#usize)
      [0x94#u8, 255#u8, 1#u8, 2#u8, 3#u8, 4#u8, 9#u8, 0#u8, 0#u8, 0#u8] (by simp)
    let message := Slice.from (head.val ++ payload.val) (by simp [payload]; scalar_tac)
    parse_frame message (9#u64) = ok (.Ok (⟨.Output, 0x04030201#u32, 9#u32⟩, payload)) ∧
    parse_output payload = ok (some (0x0807060504030201#u64, Slice.from [65#u8] (by scalar_tac))) := by
  intro payload head message
  have frame := framePayload message (9#u64) head payload rfl
  have body := outputPayload payload (.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8]
    (by simp)) (Slice.from [65#u8] (by scalar_tac)) rfl
  exact ⟨frame, body⟩

theorem missingOffset :
    let payload := Slice.from [65#u8] (by scalar_tac)
    let head := Std.Array.from (n := 10#usize)
      [0x94#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8] (by simp)
    let message := Slice.from (head.val ++ payload.val) (by simp [payload]; scalar_tac)
    parse_frame message (1#u64) = ok (.Ok (⟨.Output, 1#u32, 1#u32⟩, payload)) ∧
    parse_output payload = ok none := by
  intro payload head message
  exact ⟨framePayload message (1#u64) head payload rfl, shortOutput payload (by simp [payload])⟩

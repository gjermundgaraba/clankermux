import Codec.Funs
import V2.Errors

open Aeneas Aeneas.Std Result codec

namespace Producer

private theorem add (a b c : Std.Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨_, run, n⟩ := specResult (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))

private theorem zero : UScalar.cast_fromBool .Usize false = 0#usize :=
  UScalar.eq_of_val_eq (by simp)
private theorem z (x : Std.Usize) : 0#usize + x = ok x := add _ _ _ (by simp)
private theorem two : 1#usize + 1#usize = ok 2#usize := add _ _ _ (by simp)
private theorem three : 2#usize + 1#usize = ok 3#usize := add _ _ _ (by simp)

attribute [local simp] zero z two three lift
  core.result.Result.Insts.CoreOpsTry.branch
  sink.serialize_struct sink.serialize_field sink.skip_field sink.end
  codec.Bool.Insts.CodecEncode.serialize codec.I64.Insts.CodecEncode.serialize
  codec.alloc.string.String.Insts.CodecEncode.serialize codec.core.option.Option.Insts.CodecEncode.serialize

def cancelled (v : Bool) :=
  Encoded.record (toStr "Cancelled") 1#usize [(toStr "cancelled", some (.flag v))]

theorem flag (v : Cancelled) :
    Cancelled.Insts.CodecEncode.serialize v () = ok (.Ok (cancelled v.cancelled)) := by
  simp [Cancelled.Insts.CodecEncode.serialize, cancelled]

theorem request (v : CancelParams) :
    CancelParams.Insts.CodecEncode.serialize v () =
      ok (.Ok (.record (toStr "CancelParams") 1#usize [(toStr "id", some (.signed v.id))])) := by
  simp [CancelParams.Insts.CodecEncode.serialize]

theorem describe (v : DescribeParams) :
    DescribeParams.Insts.CodecEncode.serialize v () = ok (.Ok
      (.record (toStr "DescribeParams") (if v.method.isSome then 1#usize else 0#usize)
        [(toStr "method", v.method.map Encoded.text)])) := by
  rcases v with ⟨_|s⟩ <;> simp [DescribeParams.Insts.CodecEncode.serialize]

theorem reply {T : Type} (encoder : Encode T) (id : Std.I64) (value : T) (image : Encoded)
    (written : encoder.serialize value () = ok (.Ok image)) :
    Reply.Insts.CodecEncode.serialize encoder ⟨id,value⟩ () = ok (.Ok
      (.record (toStr "Reply") 2#usize
        [(toStr "id", some (.signed id)), (toStr "result", some image)])) := by
  simp [Reply.Insts.CodecEncode.serialize, written]

def code : WireErrorCode → V2.ErrorCode
  | .ProtocolError => .protocolError
  | .VersionMismatch => .versionMismatch
  | .InvalidRequest => .invalidRequest
  | .LimitExceeded => .limitExceeded
  | .NoSuchSession => .noSuchSession
  | .NoSuchAttachment => .noSuchAttachment
  | .NotRunning => .notRunning
  | .Running => .running
  | .SignalFailed => .signalFailed
  | .EngineMismatch => .engineMismatch
  | .ChannelInUse => .channelInUse
  | .ReadOnly => .readOnly
  | .InputOverflow => .inputOverflow
  | .TooSlow => .tooSlow
  | .Cancelled => .cancelled
  | .ScopeUnavailable => .scopeUnavailable
  | .Internal => .internal

def variant (e : V2.ErrorCode) :=
  Encoded.variant (toStr "ErrorCode")
    (@UScalar.ofNat .U32 (V2.ErrorCode.all.idxOf e) (by cases e <;> decide +kernel))
    (toStr e.name (by rw [Std.U32.max_eq]; cases e <;> decide +kernel))

theorem label (e : WireErrorCode) :
    WireErrorCode.Insts.CodecEncode.serialize e () = ok (.Ok (variant (code e))) := by
  cases e <;> rfl

theorem failure (v : ErrorMessage) :
    ErrorMessage.Insts.CodecEncode.serialize v () = ok (.Ok
      (.record (toStr "ErrorMessage") (if v.id.isSome then 3#usize else 2#usize)
        [(toStr "id", v.id.map Encoded.signed), (toStr "code", some (variant (code v.code))),
          (toStr "message", some (.text v.message))])) := by
  rcases v with ⟨_|i,e,m⟩ <;> simp [ErrorMessage.Insts.CodecEncode.serialize, label]

theorem emptyBody :
    codec.Empty.Insts.CodecEncode.serialize () () = ok (.Ok (.record (toStr "Empty") 0#usize [])) := by
  simp [codec.Empty.Insts.CodecEncode.serialize]

theorem startedBody (v : Started) :
    Started.Insts.CodecEncode.serialize v () = ok (.Ok (.record (toStr "Started") 2#usize
      [(toStr "session", some (.text v.session)), (toStr "log", some (.text v.log))])) := by
  simp [Started.Insts.CodecEncode.serialize]

private theorem four : 3#usize + 1#usize = ok 4#usize := add _ _ _ (by simp)
private theorem stillFour : 4#usize + 0#usize = ok 4#usize := add _ _ _ (by simp)
private theorem five : 4#usize + 1#usize = ok 5#usize := add _ _ _ (by simp)

theorem tailBody (v : Tail) :
    Tail.Insts.CodecEncode.serialize v () = ok (.Ok (.record (toStr "Tail")
      (if v.truncated then 5#usize else 4#usize)
      [(toStr "text", some (.text v.text)), (toStr "start_offset", some (.unsigned v.start_offset)),
       (toStr "next_offset", some (.unsigned v.next_offset)), (toStr "complete", some (.flag v.complete)),
       (toStr "truncated", if v.truncated then some (.flag true) else none)])) := by
  rcases v with ⟨_,_,_,_,_|_⟩ <;>
    simp [Tail.Insts.CodecEncode.serialize, U64.Insts.CodecEncode.serialize, four, stillFour, five,
      Shared0Bool.Insts.CoreOpsBitNotBool.not]

end Producer

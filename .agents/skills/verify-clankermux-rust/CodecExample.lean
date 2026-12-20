import CodecWrite
import CodecSingle
import V2.ErrorJson

open Aeneas Aeneas.Std Result codec

namespace Producer

mutual
inductive Renders : Encoded → V2.Json → Prop where
  | unsigned (n : Std.U64) : Renders (.unsigned n) (.int n.val)
  | signed (i : Std.I64) : Renders (.signed i) (.int i.val)
  | text (s : String) : Renders (.text s) (.str s)
  | bool (b : Bool) : Renders (.flag b) (.bool b)
  | label (e : V2.ErrorCode) : Renders (variant e) (.str e.name)
  | record {n : Std.Usize} {title : Str} {fields values}
      (size : n.val = values.length) (same : Members fields values) :
      Renders (.record title n fields) (.obj values)
inductive Members : List (Str × Option Encoded) → V2.Param.Fields → Prop where
  | nil : Members [] []
  | skip {k fields values} (rest : Members fields values) : Members ((k,none)::fields) values
  | cons (k : String) {v j fields values} (same : Renders v j) (rest : Members fields values)
      (bound : k.toByteArray.size ≤ Std.U32.max := by rw [Std.U32.max_eq]; decide +kernel) :
      Members ((toStr k bound, some v)::fields) ((k,j)::values)
end

def produced (result : Result (core.result.Result Encoded Failure)) (j : V2.Json) :=
  ∃ value, result = ok (.Ok value) ∧ Renders value j

theorem cancel (id : Std.I64) :
    produced (CancelParams.Insts.CodecEncode.serialize ⟨id⟩ ()) (.obj [("id", .int id.val)]) := by
  refine ⟨_, request _, .record (by simp) ?_⟩
  exact .cons "id" (.signed id) .nil

theorem query (s : Option String) :
    produced (DescribeParams.Insts.CodecEncode.serialize ⟨s⟩ ())
      (.obj (s.toList.map fun t => ("method", .str t))) := by
  refine ⟨_, describe _, ?_⟩
  cases s with
  | none => exact .record (by simp) (.skip .nil)
  | some t => exact .record (by simp) (.cons "method" (.text t) .nil)

theorem wrap {T : Type} (encoder : Encode T) (id : Std.I64) (value : T) (body : V2.Json)
    (child : produced (encoder.serialize value ()) body) :
    produced (Reply.Insts.CodecEncode.serialize encoder ⟨id,value⟩ ())
      (V2.Payload.replyObject id.val body) := by
  obtain ⟨image,written,rendered⟩ := child
  refine ⟨_, reply encoder id value image written, .record (by simp) ?_⟩
  exact .cons "id" (.signed id) (.cons "result" rendered .nil)

theorem answer (id : Std.I64) (found : Bool) :
    produced (pair ⟨id,⟨found⟩⟩ ())
      (V2.Payload.replyObject id.val (.obj [("cancelled", .bool found)])) := by
  refine wrap Cancelled.Insts.CodecEncode id ⟨found⟩ _ ?_
  exact ⟨_, flag _, .record (by simp) (.cons "cancelled" (.bool found) .nil)⟩

theorem reject (id : Option Std.I64) (e : WireErrorCode) (s : String) :
    produced (ErrorMessage.Insts.CodecEncode.serialize ⟨id,e,s⟩ ())
      (V2.Payload.errorObject (id.map IScalar.val) (code e) s) := by
  refine ⟨_, failure _, ?_⟩
  have fields := Members.cons "code" (.label (code e)) (.cons "message" (.text s) .nil)
  cases id with
  | none => exact .record (by simp) (.skip fields)
  | some i => exact .record (by simp) (.cons "id" (.signed i) fields)

end Producer

namespace Codec

theorem target (n : serde_json.number.Number) (i : Std.I64)
    (rep : JsonNumber.represents (.int i.val) n) :
    codec.cancel.read ⟨[("id", Member.input n)],none⟩ = ok (.Ok ⟨i⟩) := by
  have h : Rep [("id", Member.input n)] [("id", .int i.val)] :=
    .cons ⟨rfl, .number rep⟩ .nil
  have bound : Fits [("id", Member.input n)] := by
    intro k v mem
    simp at mem
    rw [mem.1, Std.U32.max_eq]; decide +kernel
  obtain ⟨r,read,actual⟩ := cancelSpec _ _ h bound
  have wanted : V2.Param.cancel [("id", .int i.val)] = some i.val :=
    (V2.Param.cancelTarget ..).mpr (by scalar_tac)
  rw [read]
  cases r with
  | Ok p =>
    rcases p with ⟨t⟩
    have same : i = t := IScalar.eq_of_val_eq (Option.some.inj (wanted.symm.trans actual))
    rw [same]
  | Err e => simp [wanted] at actual

theorem witness (msg : String) :
    codec.cancel.read ⟨[("id", .Number ⟨.PosInt 9#u64⟩)],none⟩ = ok (.Ok ⟨9#i64⟩) ∧
    Producer.produced (pair ⟨7#i64,⟨true⟩⟩ ())
      (V2.Payload.replyObject 7 (.obj [("cancelled",.bool true)])) ∧
    Producer.produced (ErrorMessage.Insts.CodecEncode.serialize ⟨some 9#i64,.Cancelled,msg⟩ ())
      (V2.Payload.errorObject (some 9) .cancelled msg) := by
  exact ⟨target ⟨.PosInt 9#u64⟩ 9#i64 (.pos 9#u64), Producer.answer 7#i64 true,
    Producer.reject (some 9#i64) .Cancelled msg⟩

end Codec

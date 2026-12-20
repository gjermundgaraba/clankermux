module
public import Codec.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace codec

abbrev core.num.error.TryFromIntError := core.num.error.IntErrorKind

def core.convert.TryFromTUNever.Blanket.try_from {T U : Type}
    (inst : core.convert.Into U T) (v : U) : Result (core.result.Result T Never) := do
  let x ← inst.into v
  ok (.Ok x)

def core.option.Option.Some.constructor {T : Type} (x : T) : Result (Option T) :=
  ok (some x)

def P.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once {T : Type}
    (f : T → Result (Option T)) (x : T) := f x

def step {T : Type} : Iter T → Result (Option T × Iter T)
  | [] => ok (none, [])
  | x::xs => ok (some x, xs)

end codec

namespace codec

def sink.serialize_struct (_ : Target) (title : Str) (n : Std.Usize) :
    Result (core.result.Result Writer Failure) :=
  ok (.Ok ⟨title,n,[]⟩)

def sink.serialize_field {T : Type} (enc : Encode T) (s : Writer) (title : Str) (x : T) :
    Result (core.result.Result Unit Failure × Writer) := do
  let child ← enc.serialize x ()
  match child with
  | .Ok v => ok (.Ok (), {s with fields := s.fields ++ [(title,some v)]})
  | .Err e => ok (.Err e,s)

def sink.skip_field (s : Writer) (title : Str) : Result (core.result.Result Unit Failure × Writer) :=
  ok (.Ok (), {s with fields := s.fields ++ [(title,none)]})

def sink.end (s : Writer) : Result (core.result.Result Encoded Failure) :=
  ok (.Ok (.record s.title s.count s.fields))

def sink.serialize_unit_variant (_ : Target) (title : Str) (index : Std.U32) (key : Str) :
    Result (core.result.Result Encoded Failure) :=
  ok (.Ok (.variant title index key))

def Bool.Insts.CodecEncode.serialize (v : Bool) (_ : Target) :
    Result (core.result.Result Encoded Failure) := ok (.Ok (.flag v))

def U64.Insts.CodecEncode.serialize (v : Std.U64) (_ : Target) :
    Result (core.result.Result Encoded Failure) := ok (.Ok (.unsigned v))

def I64.Insts.CodecEncode.serialize (v : Std.I64) (_ : Target) :
    Result (core.result.Result Encoded Failure) := ok (.Ok (.signed v))

def alloc.string.String.Insts.CodecEncode.serialize (v : String) (_ : Target) :
    Result (core.result.Result Encoded Failure) := ok (.Ok (.text v))

def core.option.Option.Insts.CodecEncode.serialize {T : Type} (enc : Encode T)
    (x : Option T) (target : Target) : Result (core.result.Result Encoded Failure) :=
  match x with
  | some v => enc.serialize v target
  | none => ok (.Ok .null)

end codec

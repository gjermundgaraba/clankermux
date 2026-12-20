module
public import Delivery.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def alloc.vec.Vec.truncate {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take n.val) (by simp))

def alloc.vec.Vec.as_mut_slice {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (v.slice, fun s => ⟨s⟩)

namespace delivery

def overwrite (v b : Bytes) (h : b.val.length ≤ v.val.length) : Bytes :=
  .from (b.val ++ v.val.drop b.val.length) (by
    simp only [List.length_append, List.length_drop, Nat.add_sub_of_le h]
    simp)

def left (v b : Bytes) : Std.Usize :=
  Std.Usize.ofNatCore (v.val.length - b.val.length)
    (by scalar_tac)

def observed (b : proto.message.Closed) (n : Std.Usize) (v : Bytes) : Seen :=
  ⟨match b.reason with | .Detached => true | _ => false, b.message, n.val, v⟩

def serde_json.to_writer (w : Window) (b : proto.message.Closed) (v : Bytes) (o : Oracle) :
    Result ((core.result.Result Unit Unit) × Window × Bytes × Oracle) := do
  match o.results with
  | [] => fail .panic
  | answer :: rest =>
    if h : answer.writes.val.length ≤ v.val.length ∧ w.free.val = v.val.length then
      ok (if answer.success then .Ok () else .Err (),
        ⟨left v answer.writes⟩,overwrite v answer.writes h.1,
        ⟨rest,o.calls ++ [observed b w.free v]⟩)
    else fail .panic

def bytes (s : Slice Std.U8) : ByteArray :=
  ⟨(s.val.map fun x => UInt8.ofNat x.val).toArray⟩

def core.str.converts.from_utf8 (s : Slice Std.U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) :=
  ok (if (String.fromUTF8? (bytes s)).isSome then .Ok s else .Err ())

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (v : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) := match v with
  | none => ok (.Break none)
  | some x => ok (.Continue x)

def core.bool.Bool.then_some {T : Type} (b : Bool) (v : T) : Result (Option T) :=
  ok (if b then some v else none)

def decode_object (s : Slice Std.U8) (o : Decode) : Result (core.result.Result Ending Unit) :=
  ok (match o s with | none => .Err () | some (r,m) => .Ok ⟨r,m⟩)

def alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def Frame.json (T : Type) (_ : Frame) : Result (core.result.Result T Error) :=
  fail .panic

def serde_json.to_vec (e : proto.message.ErrorMessage) (loss : Loss) :
    Result (core.result.Result Bytes Unit) :=
  match e.id, e.code, loss e.message with
  | none, .TooSlow, some bytes => ok (.Ok bytes)
  | _, _, _ => fail .panic

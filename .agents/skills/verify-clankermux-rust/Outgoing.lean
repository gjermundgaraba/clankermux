import Departure.Funs
import V2.Outgoing
import Writer
import Reconnect

open Aeneas Aeneas.Std Result departure
open V2.Client.Outgoing (fits limit packed header)

namespace Outgoing

abbrev Kind := departure.proto.frame.FrameType

def size (s : Connection) :=
  core.cmp.impls.OrdU64.min
    (core.cmp.impls.OrdU64.min s.welcome.limits.control_body s.welcome.limits.max_frame)
    (core.convert.num.FromU64U32.from core.num.U32.MAX)

theorem fields (s : Connection) (k : Kind) :
    (size s).val = limit s.welcome.limits.control_body.val s.welcome.limits.max_frame.val ∧
    (tag k).ctorIdx = k.ctorIdx := by
  constructor
  · simp [size,core.cmp.impls.OrdU64.min_val,limit];rfl
  · cases k <;> rfl

def admit (s : Connection) (b : Slice Std.U8) :=
  fits s.welcome.limits.control_body.val s.welcome.limits.max_frame.val Std.Usize.max b.val.length

theorem raw (s : Connection) (channel : Std.U32) (body : Slice Std.U8) :
    s.send .Request channel body =
      if fits s.welcome.limits.control_body.val s.welcome.limits.max_frame.val Std.Usize.max body.val.length then
        do
          let bytes ← s.env.pack .Request channel body
          s.send_frame bytes
      else ok (.Err (match s.env.prior with
        | some e => .Prior e
        | none => .Size (Slice.len body) (size s)),{s with sent := s.sent ++ [.ended]}) := by
  obtain ⟨n,cap,same⟩ := capV2 (size s)
  change departure.proto.limits.cap (size s) = ok n at cap
  rw [(fields s .Request).1] at same
  rw [Connection.send]
  unfold size at *
  simp [departure.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,lift,cap,same,
    Connection.ended,encode_frame,departure.tag,core.option.Option.unwrap_or_else,fits,
    Connection.send.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once]

  split
  · next no =>
    cases s.env.prior <;> simp [Nat.not_le_of_lt no]
  · next yes =>
    simp [Nat.le_of_not_lt yes]

def post (s : Connection) (data : Bytes) :=
  let r : core.result.Result Unit departure.Error := match s.env.sent data with
    | some e => .Err (.Prior e)
    | none => .Ok ()
  (r,{s with sent := s.sent ++ [Observed.offer data]})

theorem bypass (s : Connection) (k : Kind) (ch : Std.U32) (raw : Slice Std.U8)
    (body : Body) (other : k ≠ .Request) :
    s.send k ch raw = (do
      let bytes ← s.env.pack (departure.tag k) ch raw
      ok (post s bytes)) ∧
    s.send_json k ch body = ok (post s (s.env.encode (departure.tag k) ch body)) := by
  have cmp : departure.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq k .Request = ok false := by
    cases k <;> first | rfl | contradiction
  simp [Connection.send,Connection.send_json,cmp,encode_frame,encode_json_frame,
    Connection.send_frame,post]
  exact ⟨rfl,rfl⟩

def asked (s : Connection) (body : Body) :=
  {s with sent := s.sent ++ [Observed.serialize body]}

theorem request (s : Connection) (ch : Std.U32) (body : Body) :
    s.send_json .Request ch body =
      match s.env.json body with
      | .error e => ok (.Err (.Serialize e),asked s body)
      | .ok b => (asked s body).send .Request ch (alloc.vec.Vec.deref b) := by
  cases encoded : s.env.json body <;>
    simp [Connection.send_json,departure.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
      encoded,Connection.serialize,core.result.Result.map_err,
      Connection.send_json.closure.Insts.CoreOpsFunctionFnOnceTupleStringError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,asked]

theorem rejected (s : Connection) (ch : Std.U32) (body : Body) (b : Bytes)
    (encoded : s.env.json body = .ok b) (no : ¬admit s b.deref) :
    s.send_json .Request ch body = ok (.Err (match s.env.prior with
      | some e => .Prior e
      | none => .Size (alloc.vec.Vec.len b) (size s)),
      {s with sent := s.sent ++ [.serialize body,.ended]}) := by
  rw [request,encoded]
  simp only [raw]
  unfold admit at no
  have bound : ¬fits (asked s body).welcome.limits.control_body.val (asked s body).welcome.limits.max_frame.val Std.Usize.max b.deref.val.length := no
  simp only [ite_eq_right bound]
  simp [asked,alloc.vec.Vec.deref,Slice.len,alloc.vec.Vec.len]
  rfl

theorem sent (s : Connection) (body : Body) (b : Bytes) (peer : V2.Connection.Hello)
    (encoder : s.env.pack = _root_.proto.frame.encode_frame Writer.twin)
    (encoded : s.env.json body = .ok b) (yes : admit s b.deref)
    (room : 10 + b.val.length ≤ Std.Usize.max) :
    let xs := b.val.map U8.bv
    ∃ frame, s.send_json .Request 0#u32 body = ok (post (asked s body) frame) ∧
      frame.val.map U8.bv = packed 0 xs ∧
      V2.parseFrame (frame.val.map U8.bv) s.welcome.limits.max_frame.val = .ok (header 0 xs,xs) ∧
      V2.Connection.route (.established peer) (header 0 xs) s.welcome.limits.control_body.val = .request := by
  have fit := yes
  unfold admit at fit
  have val : b.deref.val = b.val := by simp [alloc.vec.Vec.deref]
  rw [val] at fit
  have size := ((V2.Client.Outgoing.bounds _ _ _ _).mp fit).2.2.1
  have max : Std.U32.max = 2^32 - 1 := by scalar_tac
  obtain ⟨frame,pack,bytes⟩ :=
    Writer.plain .Request 0#u32 b.deref (by rwa [val]) (by rw [val,max];omega)
  have eq : frame.val.map U8.bv = packed 0 (b.val.map U8.bv) := by
    rw [bytes,val]
    rfl
  refine ⟨frame,?_,eq,?_⟩
  · rw [request,encoded]
    simp only [raw]
    have bound : fits (asked s body).welcome.limits.control_body.val (asked s body).welcome.limits.max_frame.val Std.Usize.max b.deref.val.length := yes
    simp only [ite_eq_left bound]
    simp [asked,encoder,pack,Connection.send_frame,post]
    rfl
  · rw [eq]
    exact V2.Client.Outgoing.routed _ _ Std.Usize.max _ peer (by simpa using fit)

def failure : departure.Error → V2.Client.Outgoing.Failure
  | .Prior n => .ended n.val
  | .Size bytes max => .size bytes.val max.val
  | .Serialize cause => .serialize cause
  | .Protocol text => .protocol text

def start (s : Connection) (body : Body) :=
  V2.Client.Outgoing.check s.welcome.limits.control_body.val s.welcome.limits.max_frame.val
    Std.Usize.max (s.env.prior.map UScalar.val) ((s.env.json body).map fun b => b.val.map U8.bv)

theorem observation (s : Connection) (b : Bytes) (body : Body) (k : Std.Usize) :
    (post s b).2.sent = s.sent ++ [.offer b] ∧
    (post s b).2.env = s.env ∧ (post s b).2.welcome = s.welcome ∧
    ((post s b).1 = .Ok () ↔ s.env.sent b = none) ∧
    ((post s b).1 = .Err (.Prior k) ↔ s.env.sent b = some k) ∧
    (asked s body).sent = s.sent ++ [.serialize body] ∧ (asked s body).env = s.env ∧
    (asked s body).welcome = s.welcome := by
  cases q : s.env.sent b <;> simp [post,asked,q]

theorem checked (s : Connection) (body : Body)
    (encoder : s.env.pack = _root_.proto.frame.encode_frame Writer.twin)
    (room : ∀ b, s.env.json body = .ok b → admit s b.deref → 10 + b.val.length ≤ Std.Usize.max) :
    match start s body with
    | .error error => ∃ reason next,
        s.send_json .Request 0#u32 body = ok (.Err reason,next) ∧ failure reason = error ∧
        next.sent = s.sent ++ [.serialize body] ++
          (match s.env.json body with | .ok _ => [.ended] | .error _ => [])
    | .ok wire => ∃ frame,
        s.send_json .Request 0#u32 body = ok (post (asked s body) frame) ∧ frame.val.map U8.bv = wire := by
  unfold start V2.Client.Outgoing.check
  cases encoded : s.env.json body with
  | error cause =>
    simp [Except.map,request,encoded,failure,asked]
  | ok b =>
    have raw : b.deref.val = b.val := by simp [alloc.vec.Vec.deref]
    by_cases pass : admit s b.deref
    · have fits := pass
      unfold admit at fits
      rw [raw] at fits
      simp only [Except.map,List.length_map,ite_eq_left fits]
      obtain ⟨frame,call,match_,_⟩ :=
        sent s body b ⟨⟨"",""⟩,none,[]⟩ encoder encoded pass (room b encoded pass)
      exact ⟨frame,call,match_⟩
    · have no := pass
      unfold admit at no
      rw [raw] at no
      simp only [Except.map,List.length_map,ite_eq_right no]
      refine ⟨_,_,rejected s 0#u32 body b encoded pass,?_,by simp⟩
      cases s.env.prior <;> simp [failure,(fields s .Request).1]

end Outgoing

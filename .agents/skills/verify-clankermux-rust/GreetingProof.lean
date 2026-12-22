import Greeting.Funs
import V2.Greeting
import Decode
import Handshake
import Conn

open Aeneas Aeneas.Std Result
namespace GreetingProof
open greeting V2.Client.Greeting
open greeting.proto.message (Welcome Hello ErrorMessage)

private theorem bytes (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    greeting.alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s h) = ok s :=
  Rendezvous.bytesRoundtrip s h

theorem hello (app version : String) (n : app.toByteArray.size ≤ Std.U32.max)
    (v : version.toByteArray.size ≤ Std.U32.max) (engine : Option String)
    (bound : ∀ e ∈ engine, e.toByteArray.size ≤ Std.U32.max) :
    greeting.hello (toStr app n) (toStr version v) (engine.attach.map fun x => toStr x.val (bound _ x.property)) =
      ok ⟨2#u32,⟨app,version⟩,engine,alloc.vec.Vec.new String⟩ := by
  cases engine <;>
    simp [greeting.hello,core.convert.IntoFrom.into,bytes,core.option.Option.map,
      greeting.hello.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrString.call_once,
      greeting.alloc.string.ToString.Blanket.to_string,greeting.proto.VERSION]

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from
  greeting.Error.Insts.CoreConvertFromUsize.from

def packet (e : Encoder) (hello : Hello) :=
  e ⟨V2.FrameKind.hello.tag⟩ 0#u32 hello.version hello.client.name hello.client.version hello.engine hello.capabilities.val

theorem transmit (w : Writer) (e : Encoder) (h : Hello) :
    let b := (packet e h).val
    let plan := V2.Client.Greeting.transmit (w.write b) w.flushed
    greeting.start w e h = ok ((match plan.1 with | none => .Ok () | some k => .Err (.Io k)),
      {w with log := w.log ++ [some b] ++ (if plan.2 then [none] else [])}) := by
  dsimp only
  have tagEq : greeting.proto.frame.FrameType.read_discriminant .Hello = ⟨V2.FrameKind.hello.tag⟩ := rfl
  unfold packet
  cases start : w.write (e ⟨V2.FrameKind.hello.tag⟩ 0#u32 h.version h.client.name h.client.version h.engine h.capabilities.val).val <;> cases stop : w.flushed <;>
    simp [greeting.start,greeting.encode_json_frame,tagEq,Writer.write_all,Writer.flush,written,start,stop,
      V2.Client.Greeting.transmit,alloc.vec.Vec.deref]

abbrev Outcome := core.result.Result (Option Welcome) greeting.Error
abbrev Problem := Failure ErrorMessage Std.Usize

def meaning : greeting.proto.frame.FrameType → V2.FrameKind
  | .Hello => .hello
  | .Request => .request
  | .Open => .open
  | .Input => .input
  | .Viewport => .viewport
  | .Close => .close
  | .Welcome => .welcome
  | .Reply => .reply
  | .Event => .event
  | .Error => .error
  | .Attached => .attached
  | .Snapshot => .snapshot
  | .SnapshotReady => .snapshotReady
  | .SnapshotEnd => .snapshotEnd
  | .Output => .output
  | .Resized => .resized
  | .Exited => .exited
  | .Gap => .gap
  | .Closed => .closed

def read : Outcome → Option (Except Problem (Option Welcome))
  | .Ok w => some (.ok w)
  | .Err (.Wire e) => some (.error (.wire (errorView e)))
  | .Err (.Payload k e) => some (.error (.invalid (meaning k) e))
  | .Err (.Server e) => some (.error (.server e))
  | .Err (.Unexpected k) => some (.error (.unexpected (meaning k)))
  | .Err (.Io _) | .Err .Closed => none

theorem defaults :
    ∃ lim, greeting.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok lim ∧
      lim.max_frame = 1048576#u64 ∧ lim.max_frame.val = V2.Limits.defaults.maxFrame := by
  unfold greeting.proto.limits.Limits.Insts.CoreDefaultDefault.default greeting.proto.limits.MIB
  repeat erw [bind_ok]
  exact ⟨_,rfl,rfl,rfl⟩

theorem poll (d : Decoder) (xs : V2.WireBytes) (p : Parser) (ready : Decode.Related d xs)
    (fits : Decode.FitsPoll d.pos.val xs V2.Limits.defaults.maxFrame) :
    let seen := V2.Decoder.poll xs V2.Limits.defaults.maxFrame
    ∃ r endState, greeting.poll d p = ok (r,endState) ∧ read r = some (first p.welcome p.error seen) ∧
      endState.pos.val = Decode.nextPos d.pos.val seen ∧ Decode.Related endState (V2.Decoder.remaining xs seen) := by
  dsimp only
  obtain ⟨lim,initial,_,fields⟩ := defaults
  rw [← fields] at fits ⊢
  obtain ⟨r,endState,step,obs,cursor,next⟩ := Decode.pollStep ready lim.max_frame fits
  rw [← obs]
  rw [greeting.poll,initial,bind_ok,greeting.Decoder.next_frame]
  rw [step]
  cases r with
  | Err e => simp [core.result.Result.map_err,poll.closure.Insts.CoreOpsFunctionFnOnceTupleWireErrorError.call_once,
      Decode.observe,first,read];exact ⟨cursor,next⟩
  | Ok o =>
    rcases o with _ | ⟨⟨k,ch,len⟩,body⟩
    · simp [core.result.Result.map_err,Decode.observe,first,read];exact ⟨cursor,next⟩
    · cases k <;> simp [core.result.Result.map_err,Decode.observe,first,read,headerView,greeting.tag,kind,meaning] <;> try exact ⟨cursor,next⟩
      · cases result : p.welcome (body.val.map U8.bv) <;> simp [Frame.welcome,result,decode] <;> exact ⟨cursor,next⟩
      · cases result : p.error (body.val.map U8.bv) <;> simp [Frame.error,result,decode,
          greeting.Error.Insts.CoreConvertFromErrorMessage.from] <;> exact ⟨cursor,next⟩

theorem tags (t : departure.Tag) :
    meaning (greeting.tag t) = kind t ∧
    (greeting.proto.frame.FrameType.read_discriminant (greeting.tag t)).bv = (kind t).tag := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem fields (d next : Decoder) (m : Std.U64) (h : _root_.proto.frame.Header)
    (b : departure.Bytes)
    (part : _root_.proto.frame.FrameDecoder.next_frame d m = ok (.Ok (some (h,b)),next)) :
    greeting.Decoder.next_frame d m =
      ok (.Ok (some (⟨greeting.tag h.frame_type,h.channel,h.length⟩,b)),next) := by
  unfold greeting.Decoder.next_frame
  erw [part,bind_ok]
  rfl

theorem welcome (d : Decoder) (xs : V2.WireBytes) (p : Parser) (ready : Decode.Related d xs)
    (fits : Decode.FitsPoll d.pos.val xs V2.Limits.defaults.maxFrame)
    (h : V2.Header) (b : V2.WireBytes) (w : Welcome)
    (complete : V2.Decoder.poll xs V2.Limits.defaults.maxFrame = .frame h b)
    (tag : h.kind = .welcome) (parsed : p.welcome b = .ok w) :
    ∃ rest, greeting.poll d p = ok (.Ok (some w),rest) ∧
      Decode.Related rest (V2.Decoder.remaining xs (.frame h b)) := by
  obtain ⟨r,next,seen,view,_,left⟩ := poll d xs p ready fits
  rw [complete,(accepts ..).2 ⟨tag,parsed⟩] at view
  rw [complete] at left
  refine ⟨next,?_,left⟩
  cases r with
  | Ok => simp [read] at view; exact view ▸ seen
  | Err e => cases e <;> simp [read] at view

theorem continued {H : Type} (handler : client_step.Handler H) (defaultH : core.default.Default H)
    (s : client_step.Attachment H) (d : Decoder) (xs : V2.WireBytes) (p : Parser)
    (ready : Decode.Related d xs) (fits : Decode.FitsPoll d.pos.val xs V2.Limits.defaults.maxFrame)
    (h : V2.Header) (b : V2.WireBytes) (w : Welcome)
    (complete : V2.Decoder.poll xs V2.Limits.defaults.maxFrame = .frame h b)
    (tag : h.kind = .welcome) (parsed : p.welcome b = .ok w) :
    ∃ rest n, greeting.poll d p = ok (.Ok (some w),rest) ∧
      Decode.Related rest (xs.drop (V2.headerLen + b.length)) ∧
      s.open handler defaultH w = ok (Handshake.live s,Handshake.put s w n) ∧
      n.val = V2.cap w.limits.continuation.val Std.Usize.max := by
  obtain ⟨rest,found,bytes⟩ := welcome d xs p ready fits h b w complete tag parsed
  obtain ⟨n,opened,bound,_⟩ := Handshake.welcome handler defaultH s w
  exact ⟨rest,n,found,bytes,opened,bound⟩

theorem helloFields (app version : String) (n : app.toByteArray.size ≤ Std.U32.max)
    (v : version.toByteArray.size ≤ Std.U32.max) (engine : Option String)
    (bound : ∀ e ∈ engine, e.toByteArray.size ≤ Std.U32.max) (e : Encoder) :
    let expected := V2.Client.Greeting.offer app version engine
    ∃ h, greeting.hello (toStr app n) (toStr version v)
        (engine.attach.map fun x => toStr x.val (bound _ x.property)) = ok h ∧
      h.version.val = V2.protocolVersion ∧
      (⟨⟨h.client.name,h.client.version⟩,h.engine,h.capabilities.val⟩ : V2.Connection.Hello) = expected ∧
      packet e h = e ⟨V2.FrameKind.hello.tag⟩ 0#u32 2#u32 app version engine V2.Connection.defaultCapabilities := by
  exact ⟨_,hello app version n v engine bound,rfl,rfl,rfl⟩

theorem refillSize : greeting.capacity = ok 65536#usize := by
  unfold greeting.capacity
  have spec := UScalar.mul_spec (x := 64#usize) (y := 1024#usize) (by scalar_tac)
  cases eq : 64#usize * 1024#usize <;> simp [eq] at spec ⊢
  exact UScalar.eq_of_val_eq (by scalar_tac)

theorem ended (d : Decoder) (buf : Slice Std.U8) (e : Std.Usize) :
    greeting.refill d buf (.Ok 0#usize) = ok (.Err .Closed,d) ∧
    greeting.refill d buf (.Err e) = ok (.Err (.Io e),d) := by
  simp [greeting.refill]

theorem advance (d : Decoder) (xs : V2.WireBytes) (ready : Decode.Related d xs)
    (buf : Slice Std.U8) (n : Std.Usize) (pos : n.val ≠ 0) (valid : n.val ≤ buf.val.length)
    (room : UScalar.inBounds .Usize (d.buf.val.length + n.val)) :
    ∃ e, greeting.refill d buf (.Ok n) = ok (.Ok (),e) ∧ e.pos = d.pos ∧
      Decode.Related e (xs ++ (buf.val.take n.val).map U8.bv) := by
  obtain ⟨us,buffer,rfl⟩ := ready
  let s := Slice.from (buf.val.slice 0 n.val) (by scalar_tac)
  have val : s.val = buf.val.take n.val := by simp [s,List.slice]
  have get : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      buf ⟨n⟩ = ok s := by
    change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ buf = _
    rw [core.slice.index.SliceIndexRangeToUsizeSlice.index, ite_eq_left (show n.val ≤ buf.length from valid)]
  obtain ⟨e,pushed,cursor,_,more⟩ := pushBytes buffer s (by simpa [val,List.length_take,Nat.min_eq_left valid])
  refine ⟨e,?_,cursor,us ++ s.val,more,by simp [val]⟩
  change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ buf = ok s at get
  simp [greeting.refill,get,greeting.Decoder.push,pushed]

theorem pending (d : Decoder) (xs : V2.WireBytes) (p : Parser) (ready : Decode.Related d xs)
    (fits : Decode.FitsPoll d.pos.val xs V2.Limits.defaults.maxFrame)
    (waiting : V2.Decoder.poll xs V2.Limits.defaults.maxFrame = .pending)
    (buf : Slice Std.U8) (n : Std.Usize) (pos : n.val ≠ 0) (valid : n.val ≤ buf.val.length)
    (room : UScalar.inBounds .Usize (xs.length + n.val)) :
    ∃ mid e, greeting.poll d p = ok (.Ok none,mid) ∧
      greeting.refill mid buf (.Ok n) = ok (.Ok (),e) ∧ e.pos.val = 0 ∧
      Decode.Related e (xs ++ (buf.val.take n.val).map U8.bv) := by
  obtain ⟨r,mid,run,view,cursor,remainder⟩ := poll d xs p ready fits
  rw [waiting] at view cursor remainder
  have zero : mid.pos.val = 0 := cursor
  have b : Decode.Related mid xs := remainder
  have length : mid.buf.val.length = xs.length := by
    obtain ⟨us,⟨_,rfl⟩,rfl⟩ := b
    simp [unread,zero]
  obtain ⟨e,read,kept,more⟩ := advance mid xs b buf n pos valid (by rwa [length])
  refine ⟨mid,e,?_,read,by rw [kept,zero],more⟩
  cases r with
  | Ok => simp [GreetingProof.read,first] at view;exact view ▸ run
  | Err err => cases err <;> simp [GreetingProof.read,first] at view

end GreetingProof

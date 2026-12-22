import NativeReconnect
import NativeOutput
import ScopedJourney

open Aeneas Aeneas.Std Result client_step
open NativeBatch NativeReceive ScopedFixture ScopedJourney

namespace NativeReconnect.Example

def history := StreamProof.history [65#u8, 66#u8] [last]
def events : List V2.StreamEvent := [.output 1 [66], .marker (StreamProof.marker last)]
def task : entry.Task := ⟨saved, 1048576#usize, 1#u32⟩

private theorem ordered {stream z frames es} (batch : ResumedBatch.Sent stream task z history frames es) :
    StreamProof.cursor z.cursor = ⟨2,1⟩ ∧ es = events := by
  obtain ⟨stop, data, marks⟩ := batch.serves.all (by simp [history, StreamProof.history, StreamProof.marker, last]) (by decide)
  refine ⟨stop, ?_⟩
  have track : V2.track 1048576 ⟨1,0⟩ es = some (StreamProof.cursor z.cursor) := batch.serves.tracked
  change es.flatMap V2.StreamEvent.payload = [66] at data
  change es.flatMap V2.StreamEvent.records = [StreamProof.marker last] at marks
  have play := batch.ready
  match es with
  | [] => contradiction
  | .marker m :: rest =>
    simp [V2.StreamEvent.records] at marks
    simp [V2.track, marks.1, StreamProof.marker, last] at track
  | .output x xs :: rest =>
    simp only [V2.track] at track
    split at track <;> try contradiction
    rename_i valid
    obtain ⟨rfl, pos, _⟩ := valid
    obtain _ | ⟨b, bs⟩ := xs
    · contradiction
    simp [V2.StreamEvent.payload] at data
    obtain ⟨rfl, rfl, empty⟩ := data
    match rest with
    | [] => contradiction
    | .output y ys :: more =>
      simp at empty
      simp [V2.track, empty.1] at track
    | .marker m :: more =>
      simp [V2.StreamEvent.records] at marks
      rw [marks.1] at play ⊢
      cases play with | read play =>
      cases play with | read play =>
      cases more with
      | nil => rfl
      | cons => cases play

def term : Terminal Unit := ⟨(), [.write [65#u8]], fun _ _ => (), fun _ _ _ _ _ => (true, ())⟩

def viewer : entry.pages.Attachment := ⟨2#u64, ⟨"cli", "2"⟩, false, some ⟨80#u16,24#u16⟩, "reopen", none⟩

def registered (s : entry.stream.Stream) : entry.pages.Session :=
  {image s (some endCode) with attached := .from [viewer] (by scalar_tac)}

def session : client.proto.message.Session :=
  ⟨key, "", .Running, .from ["/bin/sh"] (by scalar_tac), "/", none, 80#u16, 24#u16, "", "/", .Keep,
    "", none, none, 0#u64, 0#u64, .new _, none, none, none, ⟨.Fixed, none⟩⟩

def read (s : entry.proto.message.Session) : client.proto.message.Session :=
  {session with
    id := s.id, offset := s.offset, marker := s.marker, exit := s.exit, exited_at := s.exited_at,
    attachments := .from (s.attachments.val.map fun a =>
      ⟨a.channel, ⟨a.client.name,a.client.version⟩, a.read_only, a.viewport.map fun v => ⟨v.cols,v.rows⟩,
        a.since, a.last_input⟩) (by simp)
    status := match s.status with
      | .Exited => .Exited
      | .Running => .Running
      | .Restored => .Restored}

def start : Attachment Unit := ⟨token, 8388608#usize, .Streaming term, ⟨token, 1#u64, 0#u64⟩, some session⟩
def login : Login := ⟨⟨key,false⟩, ⟨80#u16,24#u16,none,none⟩⟩
def conn : Connection :=
  ⟨⟨2#u32, ⟨"clankermux", "2"⟩, "vt", token, .new _,
    ⟨1048576#u64,65536#u64,4194304#u64,1048576#u64,10485760#u64,8388608#u64,256#u64,2048#u64,
      1024#u64,187#u64,64#u64,32#u64,10000#u64,100#u64,4096#u64,16#u64⟩⟩⟩
def factory : Factory Unit :=
  ⟨[], fun _ => none, fun _ _ => ⟨none, false, .Err (), .Err (), .Err ()⟩⟩
def decode : client_step.Decode where
  resized _ := .error ""
  exited _ := .ok (1#u64,2#u64,endCode)
  gap _ := .error ""
  closed _ := .error ""
  error _ := .error ""
def ended : Frame :=
  ⟨⟨.Exited,1#u32,39#u32⟩,⟨toStr "{\"seq\":1,\"offset\":2,\"exit\":{\"code\":17}}"⟩⟩

private theorem receivedExit {f}
    (wire : BatchWire.Linked 1#u32 1048576 f (.marker (StreamProof.marker last))) :
    Received 1#u32 1048576 decode f ended := by
  cases f with
  | Output _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,_,payload,value,_⟩ := wire
    simp [payload] at value
  | Json k c b =>
    cases b <;> cases k <;> simp [BatchWire.Linked, StreamProof.event] at wire
    · simp [StreamProof.marker, last, StreamProof.kind] at wire
    obtain ⟨rfl,eq⟩ := wire
    rename_i body
    have hit : Recorded.mk body.seq.val body.offset.val (.Exited body.exit) = last :=
      StreamProof.markers_preserved eq
    simp only [Recorded.mk.injEq, last, entry.stream.MarkerKind.Exited.injEq] at hit
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ?_⟩
    exact congrArg Except.ok (Prod.ext (UScalar.eq_of_val_eq hit.1.symm)
      (Prod.ext (UScalar.eq_of_val_eq hit.2.1.symm) hit.2.2.symm))

theorem replay :
    ∃ a z next finish traces bytes n payload rest final calls,
      Reachable ring slots [65#u8] [] a ∧
      Reconnect.Grows a [65#u8] [] z [65#u8,66#u8] [last] ∧
      Attached ⟨⟩ ⟨ok ()⟩ login start conn factory (image a none) (registered z) read ⟨0#u64,0#u64⟩ next ∧
      NativeReceive.exited next = true ∧ phase next.state = some false ∧
      ResumedBatch.Sent (withSplit z z.ring.splitAt) task finish history traces events ∧
      (∃ left right marker, traces.val = [.Output 1#u32 1#u64 left right, marker] ∧
        proto.frame.encode_output_frame Writer.twin 1#u32 1#u64 left.slice right.slice = ok bytes) ∧
      proto.frame.FrameDecoder.next_frame ⟨bytes, 0#usize⟩ 1048576#u64 =
        ok (.Ok (some (⟨.Output, 1#u32, n⟩, payload)), rest) ∧
      Decode.Related rest [] ∧
      List.Forall₂ (Received 1#u32 1048576 decode) traces.val [⟨⟨.Output,1#u32,n⟩,payload⟩, ended] ∧
      NativeBatch.Applied ⟨⟩ ⟨ok ()⟩ decode next [] [⟨⟨.Output,1#u32,n⟩,payload⟩, ended]
        events ⟨2,1⟩ final calls ∧ phase final.state = some true := by
  obtain ⟨_, a, _, _, _, first, live⟩ := online
  obtain ⟨z, _, _, offline, _⟩ := reconnect first live
  obtain ⟨_, more, exit, _⟩ := offline.finished
  have later : Reachable ring slots [65#u8,66#u8] [last] z := (live.append more).add exit
  have growth : Reconnect.Grows a [65#u8] [] z [65#u8,66#u8] [last] :=
    .add (.append .refl more) exit
  have admitted : Pages.Valid (registered z) := by
    obtain ⟨a, b, c, d⟩ := valid later (by decide) (some endCode)
    exact ⟨a, b, c, d⟩
  have json : SessionDecode read := by
    refine ⟨fun _ => rfl, ?_, fun _ => rfl⟩
    intro s
    change Pages.status s.status = _ → _
    cases h : s.status <;> simp [Pages.status, read, h]
  have ready : Ready ring slots [65#u8] [] 1 0 := by
    refine ⟨⟨by decide, by decide, ?_, ?_⟩, by decide, by decide⟩ <;> simp
  obtain ⟨next, finish, traces, es, attached, active, _, batch, _, applyFrames⟩ :=
    NativeReconnect.retained ⟨⟩ ⟨ok ()⟩ login start conn factory (terminal := term) rfl rfl rfl
      (valid live (by decide) none) admitted rfl rfl
      (old := page a) (new := page z) rfl rfl live ready growth (by decide)
      (by simp [Finality.Legal, last]) (by decide) (by change 1 < Std.U64.max; scalar_tac) json ⟨0#u64,0#u64⟩ 1048576#usize
      (by change 1048576 = min 1048576 Std.Usize.max; exact (Nat.min_eq_left (by scalar_tac)).symm)
      (by decide) (by decide) (by decide) (by change 1 + 1 < Std.Usize.max; scalar_tac)
  obtain ⟨stop, rfl⟩ := ordered batch
  have wire : List.Forall₂ (BatchWire.Linked 1#u32 1048576) traces.val events := batch.wire
  generalize eq : traces.val = fs at wire
  cases wire with | @cons f _ _ _ first more =>
  cases more with | @cons marker _ _ _ second tail =>
  cases tail
  cases f with
  | Json k c b => cases b <;> cases k <;> simp [BatchWire.Linked, StreamProof.event] at first
  | Output c off left right =>
    obtain ⟨bytes, encoded, _, poll⟩ := NativeBatch.output 1048576#u64 first
    obtain ⟨n, payload, rest, call, residual, got⟩ :=
      poll ⟨bytes, 0#usize⟩ [] ⟨bytes.val, ⟨Nat.zero_le _, by simp [unread]⟩, by simp⟩
    have facts := first
    obtain ⟨rfl,_,_,_,_,_,_,_,payloadEq,value,_⟩ := facts
    rw [payloadEq] at value
    have offset : off = 1#u64 := UScalar.eq_of_val_eq
      (V2.StreamEvent.output.inj (Option.some.inj value)).1
    subst off
    have received : List.Forall₂ (Received 1#u32 1048576 decode) traces.val [⟨⟨.Output,1#u32,n⟩,payload⟩, ended] := by
      rw [eq]
      exact .cons (got decode) (.cons (receivedExit second) .nil)
    obtain ⟨final, calls, applied⟩ := applyFrames decode [] _ received
      ⟨fun _ _ => rfl, fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ => trivial⟩⟩
    rw [stop] at applied
    exact ⟨a,z,next,finish,traces,bytes,n,payload,rest,final,calls,live,growth,attached,attached.description rfl,
      by rw [active]; rfl,batch,⟨left,right,marker,eq,encoded⟩,call,residual,received,applied,applied.phase⟩

end NativeReconnect.Example

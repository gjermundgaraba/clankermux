import HeldRun
import Bootstrap
open Aeneas Aeneas.Std Result client_step

namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def header : client.proto.frame.FrameType → client_step.proto.frame.FrameType
  | .Hello => .Hello
  | .Request => .Request
  | .Open => .Open
  | .Input => .Input
  | .Viewport => .Viewport
  | .Close => .Close
  | .Welcome => .Welcome
  | .Reply => .Reply
  | .Event => .Event
  | .Error => .Error
  | .Attached => .Attached
  | .Snapshot => .Snapshot
  | .SnapshotReady => .SnapshotReady
  | .SnapshotEnd => .SnapshotEnd
  | .Output => .Output
  | .Resized => .Resized
  | .Exited => .Exited
  | .Gap => .Gap
  | .Closed => .Closed

def frame (f : client.Frame) : Frame :=
  ⟨⟨header f.header.frame_type,f.header.channel,f.header.length⟩,f.payload⟩

def packed (frames : alloc.vec.Vec client.Frame) : alloc.vec.Vec Frame :=
  alloc.vec.Vec.from (frames.val.map frame) (by
    rw [List.length_map]; change (alloc.vec.Vec.len frames).val ≤ _
    scalar_tac)

def copy (s : client.Attachment (Terminal H))
    (decoder : client.Decoder (Terminal H)) (frames : alloc.vec.Vec client.Frame)
    (n : Std.Usize) : Attachment H :=
  ⟨s.incarnation,s.continuation,
    .Bootstrapping ⟨decoder.terminal,decoder.drain,decoder.finished,decoder.into⟩ (packed frames) n,
    ⟨s.cursor.incarnation,s.cursor.offset,s.cursor.marker⟩,s.session⟩

theorem copied (s : client.Attachment (Terminal H)) (decoder : client.Decoder (Terminal H))
    (held : alloc.vec.Vec client.Frame) (n : Std.Usize) (f : client.Frame) :
    let x := copy s decoder held n
    x.cursor.offset = s.cursor.offset ∧ x.cursor.marker = s.cursor.marker ∧
    x.cursor.incarnation = s.cursor.incarnation ∧ x.session = s.session ∧
    x.incarnation = s.incarnation ∧ x.continuation = s.continuation ∧
    x.state = .Bootstrapping ⟨decoder.terminal,decoder.drain,decoder.finished,decoder.into⟩ (packed held) n ∧
    (packed held).val = held.val.map frame ∧
    (frame f).header.frame_type.ctorIdx = f.header.frame_type.ctorIdx ∧
    (frame f).header.channel = f.header.channel ∧ (frame f).header.length = f.header.length ∧
    (frame f).payload = f.payload := by
  simp [copy,packed,frame]
  cases f.header.frame_type <;> rfl

theorem delivered (s : client.Attachment (Terminal H)) (decoder : client.Decoder (Terminal H))
    (boot : s.state = .Bootstrapping decoder (.new _) 0#usize)
    (t : Terminal H) (owns : decoder.into = .Ok t) (ready : decoder.terminal.isSome)
    (drain : decoder.drain = .Ok ()) (finished : decoder.finished)
    (frames : List client.Frame) (queue : Bootstrap.QueueStart [] frames)
    (budget : V2.Client.charge 40 (frames.map Bootstrap.len) ≤ V2.Client.heldLimit)
    (last : client.Frame) (tag : last.header.frame_type = .SnapshotEnd)
    (seen : Log H) (p : Decode)
    (tags : ∀ f ∈ frames, Bootstrap.tagged f ∧ room (frame f) p)
    (fit : s.cursor.marker.val + frames.length ≤ Std.U64.max) :
    ∃ final cost qs r next calls,
      let pre := {s with state := .Bootstrapping decoder final cost}
      let current := copy pre decoder final cost
      Bootstrap.Defers ⟨⟩ ⟨ok t⟩ ⟨.new _,none⟩ s frames pre ∧ final.val = frames ∧
      cost.val = V2.Client.charge 40 (frames.map Bootstrap.len) ∧
      Attempts h d p (transferred current t) seen (frames.map frame) qs ∧
      current.dispatch_held h d (frame last) seen p = ok (r,next,calls) ∧
      Reflects current next seen calls (V2.Client.play (start current t) qs) ∧
      same r (V2.Client.play (start current t) qs) := by
  have sameWidth : (40#usize).val = 40 := by scalar_tac
  obtain ⟨lastState,final,cost,defer,_,_,stored,charged,equal⟩ :=
    Bootstrap.accumulate ⟨⟩ ⟨ok t⟩ Bootstrap.limits.2.2 (by scalar_tac)
      s decoder _ _ boot (by simp [V2.Client.charge,Bootstrap.lengths]) frames
      (fun f mem => (tags f mem).1) (by simpa using queue) (by simpa using budget) ⟨.new _,none⟩
  have values : final.val = frames := by simpa using stored
  subst lastState
  let pre := {s with state := .Bootstrapping decoder final cost}
  let current := copy pre decoder final cost
  have list : (packed final).val = frames.map frame := by simp [packed,values]
  have sound : ∀ f ∈ (packed final).val, tagged f ∧ room f p := by
    rw [list]
    intro f mem
    obtain ⟨g,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨k,eq⟩,space⟩ := tags g inside
    refine ⟨?_,space⟩
    cases k <;> simp [tagged,frame,eq,header,Bootstrap.streamKind]
  obtain ⟨qs,r,next,calls,trace,run,outcome,result⟩ :=
    replay h d current ⟨decoder.terminal,decoder.drain,decoder.finished,decoder.into⟩
      (packed final) cost rfl t owns ready drain finished (frame last)
      (by simp [frame,tag,header]) seen p sound (by simpa [list,position,current,copy,pre] using fit)
  rw [list] at trace
  refine ⟨final,cost,qs,r,next,calls,defer,values,?_,trace,run,outcome,result⟩
  simpa [Bootstrap.lengths,values,sameWidth] using charged

end NativeReceive

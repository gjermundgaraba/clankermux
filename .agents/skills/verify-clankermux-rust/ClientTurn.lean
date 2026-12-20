import Receive
import StreamProof
import V2.Replay

open Aeneas Aeneas.Std Result client_step
open ClientReply (visible retain)
open StreamProof (byte)
open V2.Client (Turn TurnStatus Work accept)

namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def position (s : Attachment H) : V2.Cursor := ⟨s.cursor.offset.val,s.cursor.marker.val⟩

def work : Applied → Work
  | .write bytes => .write (bytes.map byte)
  | .resize c r w h _ => .resize c.val r.val w.val h.val

def operations (s : Attachment H) : List Work :=
  ((visible s.state).toList.flatMap (·.calls)).map work

def status (before : Attachment H) : core.result.Result Unit client_step.Error → TurnStatus
  | .Ok () => .applied
  | .Err (.Desync _) => .desync
  | .Err (.Protocol _) => if (visible before.state).isSome then .failed else .missing

theorem raw (s : Attachment H) (bytes : List Std.U8) (c r : Std.U16) (w height : Std.U32)
    (done : Bool) (e : client.proto.message.Exit) :
    (position s).offset = s.cursor.offset.val ∧ (position s).marker = s.cursor.marker.val ∧
    work (.write bytes) = .write (bytes.map (fun b => UInt8.ofBitVec b.bv)) ∧
    work (.resize c r w height done) = .resize c.val r.val w.val height.val ∧
    StreamProof.exit e = match e with
      | .Code n => .code n.val
      | .Signal sig => .signal sig := by
  cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def phase : State H → Option Bool
  | .Streaming _ => some false
  | .Ended (some _) => some true
  | _ => none

def Agrees (e : V2.StreamEvent) (action : Action) :=
  match e,action with
  | .output _ bytes,.Output v => v.val.map StreamProof.byte = bytes
  | .marker ⟨_,_,.resized c r⟩,.Resized x y => x.val = c ∧ y.val = r
  | .marker ⟨_,_,.exited termination⟩,.Exited value => StreamProof.exit value = termination
  | _,_ => False

def Fired (s : Attachment H) (f : Frame) (p : Decode) (seen : Calls Action (Terminal H))
    (event : V2.StreamEvent) (resized : Bool) : Prop :=
  let plan := accept (position s) event (visible s.state).isSome resized
  ∃ result after calls, s.stream h d f seen p = ok (result,after,calls) ∧
    position after = plan.cursor ∧ status s result = plan.status ∧
    operations after = operations s ++ plan.operation.toList ∧
    after.cursor.incarnation = s.cursor.incarnation ∧ after.session = s.session ∧
    (phase s.state = some false →
      phase after.state = some (decide (plan.status = .applied) && V2.Client.exits event)) ∧
    if plan.status = .applied then
      ∃ action, calls = seen ++ [(action,visible after.state,s.session)] ∧
        Agrees event action ∧ (V2.Client.exits event → after.state = .Ended (retain s.state))
    else calls = seen

theorem resizeTurn (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Resized)
    (seq off : Std.U64) (cols rows : Std.U16)
    (parsed : p.resized f.payload = .ok (seq,off,cols,rows))
    (room : s.cursor.marker.val < Std.U64.max) (t : Terminal H)
    (has : s.state = .Streaming t) :
    Fired h d s f p seen (.marker ⟨seq.val,off.val,.resized cols.val rows.val⟩)
      (t.size t.value cols rows 0#u32 0#u32).1 := by
  by_cases ok : off = s.cursor.offset ∧ seq.val = s.cursor.marker.val + 1
  · rcases result : t.size t.value cols rows 0#u32 0#u32 with ⟨done,v⟩
    have present : visible s.state = some t := by simp [has,visible]
    have run := size h d s f p seen tag seq off cols rows parsed ok.1 ok.2 t present done v result
    cases done <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · refine ⟨_,_,_,run,?_⟩
      simp [position,accept,ok.1,ok.2,has,visible,returned,operations,work,status,phase,V2.Client.exits]
    · refine ⟨_,_,_,run,?_⟩
      simp [Agrees,position,accept,ok.1,ok.2,has,visible,returned,operations,work,status,phase,V2.Client.exits]
  · have run := desync h d s f p seen seq off (.inl ⟨tag,cols,rows,parsed⟩) room ok
    refine ⟨_,_,_,run,?_⟩
    have mismatch : (off.val != s.cursor.offset.val || seq.val != s.cursor.marker.val + 1) = true := by
      simp; grind [UScalar.eq_of_val_eq]
    simp [position,status,accept,mismatch]

theorem exitTurn (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Exited)
    (seq off : Std.U64) (e : client.proto.message.Exit)
    (parsed : p.exited f.payload = .ok (seq,off,e))
    (room : s.cursor.marker.val < Std.U64.max) (t : Terminal H)
    (has : s.state = .Streaming t) :
    Fired h d s f p seen (.marker ⟨seq.val,off.val,.exited (StreamProof.exit e)⟩) true := by
  by_cases ok : off = s.cursor.offset ∧ seq.val = s.cursor.marker.val + 1
  · have run := exit h d s f p seen tag seq off e parsed ok.1 ok.2
    refine ⟨_,_,_,run,?_⟩
    simp [Agrees,position,accept,ok.1,ok.2,has,visible,ClientReply.ending,operations,status,retain,phase,V2.Client.exits]
  · have run := desync h d s f p seen seq off (.inr ⟨tag,e,parsed⟩) room ok
    refine ⟨_,_,_,run,?_⟩
    have mismatch : (off.val != s.cursor.offset.val || seq.val != s.cursor.marker.val + 1) = true := by
      simp; grind [UScalar.eq_of_val_eq]
    simp [position,status,accept,mismatch]

theorem outputTurn (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Output)
    (off : BitVec 64) (payload : V2.WireBytes)
    (wire : V2.parseOutput (f.payload.val.map U8.bv) = some (off,payload))
    (room : off.toNat + payload.length ≤ Std.U64.max) :
    Fired h d s f p seen (.output off.toNat (payload.map UInt8.ofBitVec)) true := by
  obtain ⟨r,read,same⟩ := parseOutputV2 f.payload.slice
  change r.map outputView = V2.parseOutput (f.payload.val.map U8.bv) at same
  rw [wire] at same
  rcases r with _ | ⟨n,bytes⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  by_cases good : n = s.cursor.offset
  · subst n
    cases has : visible s.state with
    | none =>
      refine ⟨_,_,_,absent h d s f p seen tag bytes read has,?_⟩
      simp [position,status,accept,has]
    | some t =>
      have fits : UScalar.inBounds .U64 (s.cursor.offset.val + bytes.val.length) := by
        simp at room; scalar_tac
      obtain ⟨final,_,total⟩ := checkedSum s.cursor.offset (UScalar.cast .U64 bytes.len) fits (by simp)
      refine ⟨_,_,_,output h d s f p seen tag bytes read t has final total,?_⟩
      have later := writeback s t {t with value := t.update t.value bytes.val, calls := t.calls ++ [Applied.write bytes.val]} has
      simp [Agrees,position,accept,status,operations,work,has,later,total,List.map_map,V2.Client.exits]
      refine ⟨fun _ _ => rfl,rfl,?_,rfl⟩
      cases st : s.state <;> simp [phase,returned,st]
      rename_i tail
      cases tail <;> simp
  · refine ⟨_,_,_,offset h d s f p seen tag n bytes read good,?_⟩
    have ne : n.val ≠ s.cursor.offset.val := fun eq => good (UScalar.eq_of_val_eq eq)
    simp [position,status,accept,ne]

end NativeReceive

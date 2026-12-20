import LastReplay
import ReadFormatter
import PagesView

open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof

def fromLast {A B : Type} (f : A → B) :
    core.result.Result A (entry.proto.message.ErrorCode × String) → Except V2.ErrorCode B
  | .Ok v => .ok (f v)
  | .Err (e,_) => .error (Publication.error e)

def pair (bytes : Commands) : List UInt8 × Bool :=
  (bytes.1.val.map StreamProof.byte, bytes.2)

def copied (t : entry.read.last_replay.Text) : V2.Read.Text := ⟨t.text,t.truncated⟩

theorem selection (d : Calls) (s : Session) (m : entry.last.Session) (src : V2.Last.Source)
    (same : ∃ result, entry.last.last_command_bytes m = ok result ∧
      value source (d.last s) = fromLast pair result)
    (proof : Last.Refines m src) :
    value source (d.last s) = V2.Last.select (Last.commands m.commands) src := by
  obtain ⟨result,run,eq⟩ := same
  rw [eq]
  unfold Last.Refines at proof
  cases choice : V2.Last.select (Last.commands m.commands) src with
  | ok v =>
    rcases v with ⟨bytes,gone⟩
    rw [choice] at proof
    obtain ⟨v,selected,projected⟩ := proof
    rw [selected] at run
    simp at run
    cases run
    simp [fromLast,pair,projected]
  | error e =>
    rw [choice] at proof
    obtain ⟨rfl,_,selected⟩ := proof
    rw [selected] at run
    simp at run
    cases run
    rfl

def dimensions (s : Size) : entry.proto.message.Size :=
  ⟨s.cols,s.rows,s.cell_width,s.cell_height⟩

def style : ReadFormat → entry.proto.message.ReadFormat
  | .Text => .Text
  | .Vt => .Vt
  | .Html => .Html

abbrev Render := Except V2.ErrorCode V2.Read.Text → Last.Output

structure Formatting (d : Calls) (i : Inputs) (convert : Render) : Prop where
  copy : ∀ t, fromLast copied (convert t) = t
  replay : ∀ bytes size format limit room,
    ∃ output, entry.read.last_replay.replay (Last.playback convert i.engine)
      bytes (dimensions size) (style format) limit room = ok output ∧
      value rendered (d.replay (bytes,size,format,limit,room)) = fromLast copied output
  other : Nonempty (Formatter d i)

theorem replay {d : Calls} {i : Inputs} {convert : Render} (h : Formatting d i convert)
    (bytes : Slice Std.U8) (size : Size) (fmt : ReadFormat) (limit room : Std.Usize) :
    value rendered (d.replay (bytes,size,fmt,limit,room)) =
      V2.Last.render i.engine (sizeOf size) (kind fmt) limit.val room.val
        (bytes.val.map fun b => b.val.toUInt8) := by
  obtain ⟨result,run,same⟩ := h.replay bytes size fmt limit room
  rw [Last.handoff] at run
  simp at run
  cases run
  have equal : StreamProof.byte = (fun b : Std.U8 => b.val.toUInt8) := by
    funext b
    apply UInt8.toBitVec_inj.mp
    change b.bv = BitVec.ofNat 8 b.bv.toNat
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [same,h.copy,equal]
  cases fmt <;> rfl

theorem live {d : Calls} {i : Inputs} {convert : Render} (fmt : Formatting d i convert)
    {s : Session} {l : Live} (body : s.body = .Live l)
    {stream c count xs ms} (r : Reachable c count xs ms stream) (fit : UScalar.inBounds .U64 xs.length)
    (split : Nat) (cs : entry.history.Commands)
    (commands : i.commands = Last.commands cs) (history : i.history = StreamProof.history xs ms)
    (capacity : i.capacity = c.val) (offset : stream.offset = ok l.stream.bytes)
    (same : ∃ result, entry.last.last_command_bytes ⟨cs,.Live ⟨withSplit stream split⟩⟩ = ok result ∧
      value source (d.last s) = fromLast pair result) :
    Helpers d i s := by
  obtain ⟨w⟩ := fmt.other
  refine ⟨?_,?_,replay fmt,w.terminal⟩
  · intro other atLive
    rw [body] at atLive
    cases atLive
    rw [(byteCursors r).2.2,checkedMk fit] at offset
    simp at offset
    rw [← offset]
    simp [history,StreamProof.history]
  · rw [commands,input,body,history,capacity]
    exact selection d s _ _ same (Last.live r fit split cs)

theorem restored {d : Calls} {i : Inputs} {convert : Render} (fmt : Formatting d i convert)
    {s : Session} {p : Parked} (body : s.body = .Parked p)
    (cs : entry.history.Commands) (commands : i.commands = Last.commands cs)
    (same : ∃ result, entry.last.last_command_bytes ⟨cs,.Parked ()⟩ = ok result ∧
      value source (d.last s) = fromLast pair result) :
    Helpers d i s := by
  obtain ⟨w⟩ := fmt.other
  refine ⟨by simp [body],?_,replay fmt,w.terminal⟩
  rw [commands,input,body]
  exact selection d s _ _ same (Last.parked cs ())

end ReadProof

import NativeBatch
import Interleave

open Aeneas Aeneas.Std Result client_step NativeReceive
open V2 (StreamEvent)
open V2.Client (Playable exits attempts)
namespace HeldPrefix

structure Matches (p : Decode) (f : client.Frame) (e : StreamEvent) : Prop where
  length : Bootstrap.len f ≤ 1048576
  kind : f.header.frame_type = Bootstrap.streamKind e.tag
  native : tagged (frame f)
  space : room (frame f) p
  decoded : event (frame f) p = some e

theorem aligned {channel limit traces events p frames}
    (wire : List.Forall₂ (BatchWire.Linked channel limit) traces events)
    (received : List.Forall₂ (NativeBatch.Received channel limit p) traces (frames.map frame))
    (cap : limit ≤ 1048576) {history : V2.History} {start stop}
    (delivery : history.Delivers limit start events stop) (bytes : history.bytes.length ≤ Std.U64.max) :
    List.Forall₂ (Matches p) frames events := by
  induction wire generalizing frames start with
  | nil =>
    cases frames with
    | nil => exact .nil
    | cons => cases received
  | @cons source e traces events linked _ ih =>
    cases frames with
    | nil => cases received
    | cons f fs =>
      cases received with
      | cons got rest =>
        obtain ⟨tag, body⟩ := NativeBatch.decoded linked got
        obtain ⟨_, first, later⟩ := V2.History.Delivers.interrupt (a := [e]) (b := events) delivery
        have kind : f.header.frame_type = Bootstrap.streamKind e.tag := by
          rcases tag with k|k|k <;> simp only [event,k] at body <;>
            obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp body <;>
            cases kind : f.header.frame_type <;>
            simp [frame,header,kind] at k <;> rfl
        exact .cons ⟨got.2.2.1.trans cap, kind, tag, NativeBatch.roomFor body first bytes, body⟩
          (ih rest later)

structure Split (p : Decode) (frames : List client.Frame) (events : List StreamEvent)
    (front held : List client.Frame) (writes tail : List StreamEvent) : Prop where
  partition : frames = front ++ held
  order : events = writes ++ tail
  earlyFrames : List.Forall₂ (Matches p) front writes
  output : ∀ f ∈ front, f.header.frame_type = .Output
  queue : Bootstrap.QueueStart [] held
  suffix : List.Forall₂ (Matches p) held tail

theorem partition {p frames events} (paired : List.Forall₂ (Matches p) frames events) :
    ∃ front held writes tail, Split p frames events front held writes tail := by
  induction paired with
  | nil => exact ⟨[],[],[],[],rfl,rfl,.nil,by simp,trivial,.nil⟩
  | @cons f e fs es head rest ih =>
    by_cases early : f.header.frame_type = .Output
    · obtain ⟨front,held,writes,tail,s⟩ := ih
      exact ⟨f::front,held,e::writes,tail,by rw [s.partition]; rfl, by rw [s.order]; rfl,
        .cons head s.earlyFrames, by simpa [early] using s.output,s.queue,s.suffix⟩
    · exact ⟨[],f::fs,[],e::es,rfl,rfl,.nil,by simp,.inr early,.cons head rest⟩

abbrev Client (H : Type) := client.Attachment (Terminal H)
abbrev Decoder (H : Type) := client.Decoder (Terminal H)

variable {H : Type} (h : Handler H) (d : core.default.Default H) (p : Decode)

def shown (dec : Decoder H) (term : Terminal H) := {dec with terminal := some term}

def stage (a : Client H) (dec : Decoder H) (off : Std.U64) (term : Terminal H) :=
  {a with
    cursor := {a.cursor with offset := off},
    state := .Bootstrapping (shown dec term) (.new _) 0#usize}

def view (a : Client H) (dec : Decoder H) (off : Std.U64) (term : Terminal H) :=
  copy (stage a dec off term) (shown dec term) (.new _) 0#usize

theorem prefixRun (a : Client H) (dec : Decoder H)
    {front writes} (pairs : List.Forall₂ (Matches p) front writes)
    (early : ∀ f ∈ front, f.header.frame_type = .Output)
    {limit stop} (off : Std.U64) (term : Terminal H)
    (tracked : V2.track limit (position (view a dec off term)) writes = some stop)
    {base seen : Log H} {prior} (before : Sent base a.session prior seen) :
    ∃ n next calls,
      NativeBatch.Dispatched h d p (view a dec off term) seen (front.map frame)
        (view a dec n next) calls ∧
      position (view a dec n next) = stop ∧ Sent base a.session (prior ++ writes) calls ∧
      next.calls.map work = term.calls.map work ++ writes.map (fun e => .write e.payload) ∧
      writes.flatMap StreamEvent.records = [] := by
  induction pairs generalizing off term seen prior with
  | nil =>
    simp only [V2.track, Option.some.injEq] at tracked
    exact ⟨off, term, seen, .nil, tracked, by simpa, by simp, rfl⟩
  | @cons f e fs events head _ ih =>
    have tag : (frame f).header.frame_type = .Output := by simp [frame, early f (by simp), header]
    have room := head.space
    have body := head.decoded
    obtain ⟨r, read, same⟩ := parseOutputV2 (frame f).payload.slice
    change r.map outputView = V2.parseOutput ((frame f).payload.val.map U8.bv) at same
    simp only [event,tag,← same] at body
    rcases r with _ | ⟨i,bytes⟩
    · contradiction
    simp only [Option.map_some,outputView, Option.some.injEq] at body
    subst e
    simp only [V2.track] at tracked
    split at tracked <;> try contradiction
    rename_i okStep
    have eq : i = off := UScalar.eq_of_val_eq okStep.1
    subst i
    have fits : UScalar.inBounds .U64 (off.val + bytes.val.length) := by
      simp only [NativeReceive.room,event,tag,← same,Option.map_some,outputView,List.length_map] at room
      change off.val + bytes.val.length ≤ Std.U64.max at room
      scalar_tac
    obtain ⟨n,_,total⟩ := checkedSum off (UScalar.cast .U64 bytes.len) fits (by simp)
    let written := {term with
      value := term.update term.value bytes.val,
      calls := term.calls ++ [Applied.write bytes.val]}
    let heard := seen ++ [(Action.Output ⟨bytes⟩,some written,a.session)]
    have call := output h d (view a dec off term) (frame f) p seen tag bytes read term rfl n total
    have dispatched := immediate h d _ _ _ rfl _ tag _ _ _ _ call
    have rest : V2.track limit (position (view a dec n written)) events = some stop := by
      change V2.track limit ⟨n.val,a.cursor.marker.val⟩ events = _
      rw [total]
      simpa only [List.length_map] using! tracked
    have sent : Sent base a.session
        (prior ++ [.output off.val (bytes.val.map StreamProof.byte)]) heard :=
      .push written before rfl
    obtain ⟨finish, last, calls, tail, pos, logged, ops, empty⟩ :=
      ih (fun f mem => early f (by simp [mem])) n written rest sent
    refine ⟨finish, last, calls, .cons dispatched tail, pos, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append, List.map_map, Function.comp_def,
        StreamProof.byte] using! logged
    · simpa [written, work, List.map_map, Function.comp_def, StreamProof.byte, StreamEvent.payload] using! ops
    · simpa [StreamEvent.records] using empty

private theorem remaining {front writes tail}
    (pairs : List.Forall₂ (Matches p) front writes)
    (early : ∀ f ∈ front, f.header.frame_type = .Output)
    (ready : Playable false (attempts (writes ++ tail)) (writes ++ tail)) :
    Playable false (attempts tail) tail := by
  induction pairs with
  | nil => exact ready
  | @cons f e fs events head _ ih =>
    have tag := (early f (by simp)).symm.trans head.kind
    have running : exits e = false := by
      rcases e with ⟨_,_⟩ | ⟨_,_,(_|_)⟩ <;> first | rfl | contradiction
    cases ready with
    | read next =>
      rw [running] at next
      exact ih (fun f mem => early f (by simp [mem])) next

structure Prepared (a : Client H) (dec : Decoder H) (term : Terminal H) (base : Log H)
    (frames : List client.Frame) (events : List StreamEvent) (history : V2.History) (limit : Nat)
    (stop : V2.Cursor) (held : List client.Frame) (tail : List StreamEvent)
    (n : Std.U64) (next : Terminal H) (seen : Log H) : Prop where
  boot : a.state = .Bootstrapping dec (.new _) 0#usize
  early : ∃ front writes,
    Split p frames events front held writes tail ∧
    NativeBatch.Dispatched h d p (copy a dec (.new _) 0#usize) base (front.map frame)
      (view a dec n next) seen ∧
    Sent base a.session writes seen ∧
    next.calls.map work = term.calls.map work ++ writes.map (fun e => .write e.payload) ∧
    writes.flatMap StreamEvent.records = [] ∧
    history.Delivers limit (position (copy a dec (.new _) 0#usize)) writes (position (view a dec n next))
  ready : Playable false (attempts tail) tail
  remaining : history.Delivers limit (position (view a dec n next)) tail stop

theorem prepare {stream task z history traces events}
    (batch : ResumedBatch.Sent stream task z history traces events)
    (cap : task.max_frame.val ≤ 1048576) (bytes : history.bytes.length ≤ Std.U64.max)
    (a : Client H) (dec : Decoder H) (term : Terminal H) (base : Log H)
    (boot : a.state = .Bootstrapping dec (.new _) 0#usize) (visible : dec.terminal = some term)
    (cut : position (copy a dec (.new _) 0#usize) = StreamProof.cursor task.cursor)
    (frames : List client.Frame)
    (delivered : List.Forall₂ (NativeBatch.Received task.channel task.max_frame.val p) traces.val
      (frames.map frame)) :
    ∃ held tail n next seen, Prepared h d p a dec term base frames events history task.max_frame.val
      (StreamProof.cursor z.cursor) held tail n next seen := by
  obtain ⟨front, held, writes, tail, split⟩ :=
    partition (aligned batch.wire delivered cap batch.serves.toDelivers bytes)
  have ready := batch.ready
  have delivery := batch.serves.toDelivers
  rw [split.order] at ready delivery
  rw [← cut] at delivery
  obtain ⟨mid, first, rest⟩ := delivery.interrupt
  have initial : view a dec a.cursor.offset term = copy a dec (.new _) 0#usize := by
    simp [view, copy, stage, shown, visible]
  have tracked := first.tracked
  rw [← initial] at tracked
  obtain ⟨n, next, seen, dispatched, pos, sent, ops, marks⟩ :=
    prefixRun h d p a dec split.earlyFrames split.output a.cursor.offset term tracked
      (base := base) .start
  rw [initial] at dispatched
  subst mid
  exact ⟨held, tail, n, next, seen, boot, ⟨front, writes, split, dispatched, sent, ops, marks, first⟩,
    remaining p split.earlyFrames split.output ready, rest⟩

end HeldPrefix

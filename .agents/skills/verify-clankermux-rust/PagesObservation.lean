import PagesCopies

open Aeneas Aeneas.Std Result entry pages
open core.iter.traits.iterator
open Session.to_proto.closure.Insts
namespace Pages

def viewer (a : Attachment) : proto.message.AttachmentInfo :=
  ⟨a.id, a.client, a.read_only, a.viewport, a.since, a.last_input⟩

theorem attach (a : Attachment) : a.to_proto = ok (viewer a) := by
  simp [Attachment.to_proto, viewer, peerCopy, stringCopy, alloc.string.String.Insts.CoreCloneClone.clone]

noncomputable abbrev mapper :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (IteratorSliceIter Attachment) CoreOpsFunctionFnMutTupleShared0AttachmentAttachmentInfo

private theorem walk (s : Slice Attachment) (i : Nat) (acc : List proto.message.AttachmentInfo) :
    alloc.vec.FromIteratorVec.iterToList mapper ⟨⟨s, i⟩, ()⟩ acc =
      ok (acc.reverse ++ (s.val.drop i).map viewer) := by
  rw [alloc.vec.FromIteratorVec.iterToList]
  by_cases h : i < s.val.length
  · have ih := walk s (i + 1) (viewer s.val[i] :: acc)
    simp [mapper, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next, h, CoreOpsFunctionFnMutTupleShared0AttachmentAttachmentInfo,
      CoreOpsFunctionFnMutTupleShared0AttachmentAttachmentInfo.call_mut, attach]
    rw [List.drop_eq_getElem_cons (l := s.val.map viewer) (by simpa using h)]
    simpa [mapper, CoreOpsFunctionFnMutTupleShared0AttachmentAttachmentInfo] using! ih
  ·
    simp [mapper, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next, h, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
termination_by s.val.length - i

def viewers (a : alloc.vec.Vec Attachment) : alloc.vec.Vec proto.message.AttachmentInfo :=
  .from (a.val.map viewer) (by simp)

theorem attachments (a : alloc.vec.Vec Attachment) :
    core.iter.traits.iterator.Iterator.collect.default mapper
       (core.iter.traits.collect.FromIteratorVec proto.message.AttachmentInfo)
       ⟨⟨a.slice, 0⟩, ()⟩ = ok (viewers a) := by
  unfold Iterator.collect.default
  simp [alloc.vec.FromIteratorVec.from_iter, walk, viewers, alloc.vec.Vec.val, core.iter.traits.collect.IntoIterator.Blanket.into_iter]

def coords (b : pages.Body) : V2.Cursor :=
  match b with
  | .Live l => ⟨l.stream.start.val + l.stream.ring.items.length, l.stream.latest_seq.val⟩
  | .Parked p => ⟨p.offset.val, p.marker.val⟩

theorem history {l : Live} {c n xs ms} (r : Reachable c n xs ms l.stream) :
    coords (.Live l) = ⟨xs.length, ms.length⟩ := by
  have ⟨_, st, ring⟩ := historyBytes r
  simp [coords, st, ring, (historyMarkers r).2.1]

def title : pages.Body → String
  | .Live l => l.term.caption
  | .Parked p => p.title

def pwd : pages.Body → String
  | .Live l => l.term.path
  | .Parked p => p.pwd

structure Valid (s : Session) : Prop where
  titleLen : (title s.body).utf8ByteSize ≤ Std.U32.max
  pathLen : (pwd s.body).utf8ByteSize ≤ Std.U32.max
  ring : ∀ l, s.body = .Live l → l.stream.ring.items.length ≤ Std.Usize.max
  offset : (coords s.body).offset ≤ Std.U64.max

theorem cursor (s : Session) (h : Valid s) :
    ∃ c, s.cursor = ok c ∧ (⟨c.offset.val, c.marker.val⟩ : V2.Cursor) = coords s.body := by
  cases eq : s.body with
  | Parked p => exact ⟨⟨p.offset,p.marker⟩, by simp [Session.cursor, eq], rfl⟩
  | Live l =>
    have size := h.ring l eq
    have big := h.offset
    rw [eq] at big
    change l.stream.start.val + l.stream.ring.items.length ≤ Std.U64.max at big
    have he : l.stream.offset = UScalar.tryMk .U64 (coords (.Live l)).offset := by
      unfold stream.Stream.offset alloc.collections.vec_deque.VecDeque.len
      rw [checkedMk (by scalar_tac)]
      simp only [lift, bind_ok, checkedAdd, castVal, UScalar.ofNatCore_val_eq, coords]
    have hb : UScalar.inBounds .U64 (coords (.Live l)).offset := by
      simp only [coords]
      scalar_tac
    refine ⟨⟨UScalar.ofNatCore _ hb, l.stream.latest_seq⟩, ?_, ?_⟩
    · simp [Session.cursor, eq, he, checkedMk hb, stream.Stream.impl.latest_seq]
    · simp [UScalar.ofNatCore_val_eq, coords]

def full (s : Session) : V2.Session where
  id := s.id
  label := s.label
  status := V2.Status.ofObservation (match s.body with | .Live _ => true | .Parked _ => false) s.exited_at
  argv := s.argv.val
  cwd := s.cwd
  pid := match s.body with
    | .Live l => l.pid.map UScalar.val
    | .Parked _ => none
  cols := match s.body with
    | .Live l => l.term.columns.val
    | .Parked p => p.cols.val
  rows := match s.body with
    | .Live l => l.term.lines.val
    | .Parked p => p.rows.val
  title := V2.truncate (title s.body) s.text_limit.val
  pwd := V2.truncate (pwd s.body) s.text_limit.val
  onExit := onExit s.on_exit
  createdAt := s.created_at
  exitedAt := s.exited_at
  exit := s.exit.map StreamProof.exit
  cursor := coords s.body
  attachments := s.attached.val.map fun a =>
    ⟨a.id.val, peer a.client, a.read_only, a.viewport.map Sizing.cells, a.since, a.last_input⟩
  command := s.commands.map command
  programStatus := some (s.records.all.val.map record)
  attention := s.records.selected.map attention
  size := ⟨Sizing.policy s.size_policy, s.size_owner.map UScalar.val⟩

set_option maxHeartbeats 1000000 in
theorem session (s : Session) (h : Valid s) (inspect : Bool) :
    ∃ t, s.to_proto inspect = ok t ∧ project t = (full s).view inspect := by
  obtain ⟨c, ck, proj⟩ := cursor s h
  have ht := truncate _ s.text_limit h.titleLen
  have hp := truncate _ s.text_limit h.pathLen
  have av := attachments s.attached
  unfold mapper at av
  have avEq : Slice.from s.attached.val s.attached.property = s.attached.slice := by
    apply Slice.ext; simp [alloc.vec.Vec.val]
  cases b : s.body <;>
    simp [b, title, pwd] at ht hp proj <;>
    simp [Session.to_proto, b, Screen.cols, Screen.rows, Screen.title, Screen.normalized_pwd,
      ck, alloc.string.String.Insts.CoreCloneClone.clone, ht, hp, stringCopy,
      vectorCopy alloc.string.String.Insts.CoreCloneClone _ (fun _ => rfl),
      optionCopy proto.message.Exit.Insts.CoreCloneClone _ exitCopies,
      optionCopy proto.message.Attention.Insts.CoreCloneClone _ attentionCopy,
      alloc.vec.Vec.deref, core.slice.Slice.iter, Iterator.map.default, avEq, av,
      Commands.current, Records.attention, core.bool.Bool.then,
      Session.to_proto.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecStatusRecord.call_once,
      Records.resolved, recordsCopy, Session.status] <;>
    cases inspect <;> cases ex : s.exited_at <;> simp <;>
    simp [project, full, V2.Session.view, b, ex, status, V2.Status.ofObservation, title, pwd, proj, viewers,
      Function.comp_def, viewer, attachment]

end Pages

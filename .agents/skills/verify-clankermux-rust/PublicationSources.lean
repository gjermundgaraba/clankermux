import Iterators
import Publication
import PagesCopies

open Aeneas Aeneas.Std Result entry entry.journal.publication proto.message
open alloc.collections.vec_deque

namespace Publication

def append (p : Pending) (xs : List Event) : Pending := {p with items := p.items ++ xs}

open IteratorProof alloc.vec.into_iter

private theorem loopAll (xs : IntoIter Event) (p : Pending) :
    Pending.emit_all_loop xs p = ok (append p xs.val) := by
  unfold Pending.emit_all_loop
  rw [loop.eq_1]
  cases h : xs.val with
  | nil => simp [Pending.emit_all_loop.body, nextEmpty xs h, append]
  | cons e es =>
    have le : es.length ≤ Std.Usize.max := by
      have bound := (show alloc.vec.Vec Event from xs).slice.property
      change xs.val.length ≤ Std.Usize.max at bound
      rw [h] at bound; simp at bound; omega
    let tail := iterOf es le
    have more := loopAll tail (append p [e])
    have rest : tail.val = es := by simp [tail, iterOf]
    rw [rest] at more
    have step : Pending.emit_all_loop.body xs p = ok (.cont (tail, append p [e])) := by
      cases e <;> simp [Pending.emit_all_loop.body, nextSome xs h le, Pending.emit,
        VecDeque.push_back, append, tail]
    simpa [Pending.emit_all_loop, step, append, h] using more
termination_by xs.val.length
decreasing_by simp [iterOf, h]

theorem emitAll (p : Pending) (v : alloc.vec.Vec Event) :
    Pending.emit_all p v = ok (append p v.val) := by
  rw [Pending.emit_all, intoIter, bind_ok]
  exact loopAll v p

theorem finish (p : Pending) (tail : Option Event) :
    Pending.finish p tail = ok (append p tail.toList) := by
  cases tail <;> simp [Pending.finish, Pending.emit, VecDeque.push_back, append]

theorem changed (change : Option proto.message.Session) :
    Pending.changes change = ok (change.map .SessionChanged) := by
  cases change <;> simp [Pending.changes, core.option.Option.map,
    Pending.changes.closure.Insts.CoreOpsFunctionFnOnceTupleSessionEvent.call_once]

theorem emitSession (p : Pending) (v : alloc.vec.Vec Event) (change : Option proto.message.Session) :
    ∃ out, Pending.emit_session p v change = ok out ∧
      out.items.map project = p.items.map project ++
        V2.Publication.changes (v.val.map project) (change.map Pages.project) := by
  cases change <;> simp [Pending.emit_session, changed, emitAll, finish,
    V2.Publication.changes, append, project]

theorem created (p : Pending) (s : proto.message.Session) :
    ∃ out, Pending.register p s = ok (s, out) ∧
      Pending.command p (some s) = ok out ∧
      out.items.map project = p.items.map project ++ V2.Publication.creation (some (Pages.project s)) ∧
      Pending.command p none = ok p ∧
      p.items.map project = p.items.map project ++ V2.Publication.creation none := by
  refine ⟨append p [.SessionCreated s], ?_⟩
  simp [Pending.register, Pages.sessionCopy, Pending.command, Pending.insert_entry, Pending.emit, VecDeque.push_back,
    append, V2.Publication.creation, project]

abbrev Edges := VecDeque Edge alloc.alloc.Global

def sectionEdges (key : Std.U64) (automatic : Bool) : Edges :=
  ⟨[.Acquire key, .LockSession, .Install key, .Seal, .Drain, .UnlockSession,
    .Flush, .Publish, .Release key] ++ if automatic then [.Automatic] else [], 0⟩

theorem critical (p : Pending) (key : Std.U64) (v : alloc.vec.Vec Event) (s : proto.message.Session) :
    let auto := V2.Publication.removeOnExit (Pages.project s)
    p.critical key v s =
      ok ((s.id, auto, some key, sectionEdges key auto), append p (v.val ++ [.SessionExited s])) := by
  cases h : s.on_exit <;>
    simp [Pending.critical, emitAll, finish, VecDequeTGlobal.new, VecDeque.push_back,
      alloc.string.String.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift, append,
      OnExit.Insts.CoreCmpPartialEqOnExit.eq, OnExit.read_discriminant, Pages.project,
      Pages.onExit, V2.Publication.removeOnExit, sectionEdges, h]

def retirementEdges (gate winner : Option Std.U64) (lock : Std.U64) (busy : Bool) : Edges :=
  ⟨gate.toList.map Edge.Wait ++ [.Retire] ++
    if winner.isSome then
      [.LockSession, .Mark, .Close, .Wake, .UnlockSession, .Probe lock] ++
        (if busy then [.Join lock] else []) ++ [.Erase, .Publish]
    else [], 0⟩

theorem withdraw (p : Pending) (id : String) (gate winner : Option Std.U64)
    (lock : Std.U64) (busy : Bool) :
    p.withdraw id gate winner lock busy = ok (retirementEdges gate winner lock busy,
      if winner.isSome then append p [.SessionRemoved id] else p) := by
  cases gate <;> cases winner <;> cases busy <;>
    simp [Pending.withdraw, Pending.emit, VecDequeTGlobal.new, VecDeque.push_back,
      core.clone.impls.CloneU64.clone, lift, append, retirementEdges]

theorem ended (p : Pending) (v : alloc.vec.Vec Event) (s : proto.message.Session) :
    let view := Pages.project s
    ∃ last out, Pending.ended p v s = ok ((view.id, V2.Publication.removeOnExit view), last) ∧
      last.items.map project = p.items.map project ++ V2.Publication.ended (v.val.map project) view ∧
      Pending.removed last s.id = ok out ∧
      out.items.map project = V2.Publication.removed (last.items.map project) view.id ∧
      (s.status = .Exited → s.exit.isSome →
        out.items.map project = p.items.map project ++ v.val.map project ++
          [.sessionExited view, .sessionRemoved view.id] ∧
        V2.Publication.Event.valid (.sessionExited view)) := by
  let last := append p (v.val ++ [.SessionExited s])
  refine ⟨last, append last [.SessionRemoved s.id], ?_, ?_, ?_, ?_, ?_⟩
  · have call := critical p (0#u64) v s
    simp [Pending.ended, call, last, Pages.project]
  · simp [last, append, V2.Publication.ended, project]
  · simp [Pending.removed, Pending.emit, VecDeque.push_back, append]
  · simp [append, V2.Publication.removed, project, Pages.project]
  · intro exited recorded
    have order := V2.Publication.exitThenRemoval (p.items.map project ++ v.val.map project)
      (Pages.project s) (by simp [Pages.project, exited, Pages.status]) (by simpa [Pages.project] using recorded)
    refine ⟨?_, order.2⟩
    rw [← order.1]
    simp [last, append, V2.Publication.removed, V2.Publication.ended, project, Pages.project]

theorem opening (s : journal.publication.Attached) (id : Std.U64) (o : journal.publication.Open) (a : Attachment)
    (last : s.attached.val.getLast? = some a) (room : s.events.val.length < Std.Usize.max) :
    ∃ t, opened s id o = ok t ∧ t.id = s.id ∧ t.attached = s.attached ∧
      t.events.val.map project = s.events.val.map project ++
        [.attachmentOpened s.id id.val (Pages.peer a.client) o.read_only] := by
  obtain ⟨v, added, eq⟩ := specResult (s.events.push_spec
    (.AttachmentOpened s.id id a.client o.read_only) room)
  refine ⟨{s with events := v}, ?_, rfl, rfl, by simp [eq, project]⟩
  have last' : s.attached.deref.val.getLast? = some a := by simpa [alloc.vec.Vec.deref] using last
  simp [opened, alloc.string.String.Insts.CoreCloneClone.clone, core.slice.Slice.last, last',
    core.option.Option.expect, Pages.peerCopy, added]

def ending : End → V2.Publication.End
  | .Disconnected => .disconnected
  | .Frame (.Error e _) => .error (error e)
  | .Frame (.Closed c) => .closed (match c.reason with
    | .Closed => .closed
    | .Removed => .removed
    | .Stopping => .stopping
    | .Detached => .detached)

theorem finished (t : journal.publication.Task) (v : alloc.vec.Vec Event)
    (s : proto.message.Session) (cause : End) :
    ∃ next, t.finished cause v s = ok next ∧ next.id = t.id ∧
      next.registry.items.map project = t.registry.items.map project ++ v.val.map project ++
        V2.Publication.close (Pages.project s) t.id.val (ending cause) ∧
      Task.closed ⟨append t.registry v.val, t.id⟩ cause s = ok next := by
  have text : entry.journal.literal (toStr "disconnected") = ok "disconnected" := Journal.diagnostic _ _
  have codes (c : ErrorCode) : error_text c = ok (error c).name := by cases c <;> rfl
  rcases cause with _ | (⟨_ | _ | _ | _, msg⟩ | ⟨code, msg⟩) <;>
    simp [Task.closed, Task.finished, emitAll, finish, changed, append,
      Pages.sessionCopy, core.bool.Bool.then_some, Pending.emit, VecDeque.push_back,
      alloc.string.String.Insts.CoreCloneClone.clone, closed_text, codes, text, project,
      V2.Publication.close, ending, V2.Publication.End.reason, V2.AttachmentEnd.Reason.name, Pages.project]

theorem closing (t : journal.publication.Task) (s : proto.message.Session) (cause : End) :
    ∃ next, t.closed cause s = ok next ∧ next.id = t.id ∧
      next.registry.items.map project = t.registry.items.map project ++
        V2.Publication.close (Pages.project s) t.id.val (ending cause) := by
  obtain ⟨next, _, id, events, close⟩ := finished t (.new _) s cause
  exact ⟨next, by simpa [append] using close, id, by simpa using events⟩

theorem Example.closeBatch (s : proto.message.Session) (bound : 2 ≤ Std.Usize.max) :
    let batch : alloc.vec.Vec Event := .from [.Bell s.id, .SessionChanged s] bound
    let before := [.bell s.id, .sessionChanged (Pages.project s)]
    ∃ lost removed,
      Task.finished ⟨⟨[], 0⟩, 7#u64⟩ .Disconnected batch s = ok lost ∧
      Task.finished ⟨⟨[], 0⟩, 7#u64⟩ (.Frame (.Closed ⟨.Removed, none⟩)) batch s = ok removed ∧
      lost.registry.items.map project = before ++
        [.attachmentClosed s.id 7 "disconnected", .sessionChanged (Pages.project s)] ∧
      removed.registry.items.map project = before ++ [.attachmentClosed s.id 7 "removed"] := by
  intro batch before
  obtain ⟨lost, ran, _, shown, _⟩ := finished ⟨⟨[], 0⟩, 7#u64⟩ batch s .Disconnected
  obtain ⟨removed, went, _, seen, _⟩ :=
    finished ⟨⟨[], 0⟩, 7#u64⟩ batch s (.Frame (.Closed ⟨.Removed, none⟩))
  exact ⟨lost, removed, ran, went, shown, seen⟩

def summary (a : Announced) : V2.Publication.Announcement :=
  ⟨a.title, a.pwd, a.attention.map Pages.attention, a.command.map Pages.command⟩

theorem announceStart :
    Announced.Insts.CoreDefaultDefault.default = ok ⟨"", "", none, none⟩ := by
  simp [Announced.Insts.CoreDefaultDefault.default, alloc.string.String.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default]

theorem fields (s : proto.message.Session) :
    ∃ a, announced s = ok a ∧ summary a = V2.Publication.summary (Pages.project s) := by
  simp [announced, alloc.string.String.Insts.CoreCloneClone.clone,
    Pages.optionCopy Attention.Insts.CoreCloneClone _ Pages.attentionCopy,
    summary, Pages.project, V2.Publication.summary]

private theorem optionEq {T U : Type} [DecidableEq U] (eq : core.cmp.PartialEq T T)
    (f : T → U) (h : ∀ x y, eq.eq x y = ok (decide (f x = f y))) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq eq a b =
      ok (decide (a.map f = b.map f)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, h]


private theorem stringEq (x y : Option String) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq alloc.string.String.Insts.CoreCmpPartialEqString
      x y = ok (decide (x = y)) := by
  cases x <;> cases y <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq, beq_eq_decide]

private theorem attentionEq (a b : Attention) :
    Attention.Insts.CoreCmpPartialEqAttention.eq a b = ok (decide (Pages.attention a = Pages.attention b)) := by
  have state (x y : ProgramState) : ProgramState.Insts.CoreCmpPartialEqProgramState.eq x y =
      ok (decide (Pages.program x = Pages.program y)) := by cases x <;> cases y <;> simp [ProgramState.Insts.CoreCmpPartialEqProgramState.eq, ProgramState.read_discriminant, Pages.program]
  simp [Attention.Insts.CoreCmpPartialEqAttention.eq, state, stringEq, Pages.attention,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq, beq_eq_decide]
  split_ifs <;> simp_all

private theorem commandEq (a b : Command) :
    Command.Insts.CoreCmpPartialEqCommand.eq a b = ok (decide (Pages.command a = Pages.command b)) := by
  have u64 (x y : Std.U64) : core.cmp.PartialEqU64.eq x y = ok (decide (x.val = y.val)) := by
    simp
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  have i32 (x y : Std.I32) : core.cmp.PartialEqI32.eq x y = ok (decide (x.val = y.val)) := by
    simp
    exact ⟨fun h => h ▸ rfl, IScalar.eq_of_val_eq⟩
  simp [Command.Insts.CoreCmpPartialEqCommand.eq, optionEq core.cmp.PartialEqU64 _ u64,
    optionEq core.cmp.PartialEqI32 _ i32, Pages.command]
  split_ifs <;> simp_all

private theorem summaryEq (a b : Announced) :
    Announced.Insts.CoreCmpPartialEqAnnounced.eq a b = ok (decide (summary a = summary b)) := by
  simp [Announced.Insts.CoreCmpPartialEqAnnounced.eq, summary,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq, beq_eq_decide,
    optionEq Attention.Insts.CoreCmpPartialEqAttention _ attentionEq,
    optionEq Command.Insts.CoreCmpPartialEqCommand _ commandEq]
  split_ifs <;> simp_all

theorem announcement (a : Activity) (s : proto.message.Session)
    (room : a.events.val.length < Std.Usize.max) :
    ∃ next, a.announce s = ok next ∧
      summary next.announced = V2.Publication.summary (Pages.project s) ∧
      next.events.val.map project = a.events.val.map project ++
        V2.Publication.announce (summary a.announced) (Pages.project s) := by
  obtain ⟨now, read, fields⟩ := fields s
  obtain ⟨v, push, saved⟩ := specResult (a.events.push_spec (.SessionChanged s) room)
  by_cases same : summary now = summary a.announced <;>
    simp [Activity.announce, read, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, summaryEq,
      same, push, saved, V2.Publication.announce, ← fields, project]

end Publication

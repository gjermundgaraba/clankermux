import History.Funs
open Aeneas Aeneas.Std Result entry

namespace History

open alloc.collections.vec_deque.iter.Iter.Insts
open history.Commands.current.closure.Insts

theorem current (s : history.Commands) :
    history.Commands.current s = ok (s.list.items.filter (fun c => c.output.isSome)).getLast? := by
  simp only [history.Commands.current, alloc.collections.vec_deque.VecDeque.iter, bind_ok]
  generalize s.list.items = xs
  induction xs using List.reverseRecOn <;>
    rw [core.iter.traits.double_ended.DoubleEndedIterator.rfind.default.eq_1] <;>
    simp [CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
      CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back]
  case nil => rfl
  case append_singleton xs c ih =>
    cases h : c.output.isSome <;>
      simp [CoreOpsFunctionFnMutTupleShared1Shared0CommandBool,
        CoreOpsFunctionFnMutTupleShared1Shared0CommandBool.call_mut,
        core.option.Option.is_some, h]
    · simpa using ih
    · rfl

theorem currentOutput (s : history.Commands) (c : proto.message.Command)
    (h : history.Commands.current s = ok (some c)) : c.output.isSome = true := by
  rw [current, Result.ok.injEq] at h
  exact (List.mem_filter.mp (List.mem_of_getLast? h)).2

theorem currentNone (s : history.Commands) :
    history.Commands.current s = ok none ↔ ∀ c ∈ s.list.items, c.output = none := by
  simp [current]

private noncomputable abbrev copiedCommands :=
  core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
    (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      proto.message.Command) proto.message.Command.Insts.CoreMarkerCopy

private theorem collectCommands (xs acc : List proto.message.Command) :
    alloc.vec.FromIteratorVec.iterToList copiedCommands ⟨xs⟩ acc = ok (acc.reverse ++ xs) := by
  induction xs generalizing acc <;>
    rw [alloc.vec.FromIteratorVec.iterToList] <;>
    simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next,
      alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, *]

theorem allCommands (s : history.Commands) (fit : s.list.items.length ≤ Std.Usize.max) :
    ∃ v, s.all = ok v ∧ v.val = s.list.items := by
  refine ⟨.from s.list.items fit, ?_, by simp⟩
  simp [history.Commands.all, alloc.collections.vec_deque.VecDeque.iter,
    alloc.vec.FromIteratorVec.from_iter, collectCommands, fit]

theorem loadCommands (v : alloc.vec.Vec proto.message.Command) :
    ∃ s, history.Commands.load v = ok s ∧ s.list.items = v.val := by
  simp [history.Commands.load, alloc.collections.vec_deque.VecDeque.Insts.CoreConvertFromVec.from]

theorem allAfterLoad (v : alloc.vec.Vec proto.message.Command) :
    (history.Commands.load v >>= history.Commands.all) = ok v := by
  obtain ⟨s, load, items⟩ := loadCommands v
  obtain ⟨w, all, vals⟩ := allCommands s (items ▸ v.property)
  simp [load, all, alloc.vec.Vec.ext w v (vals.trans items)]

theorem restoredCurrent (s : history.Commands) (fit : s.list.items.length ≤ Std.Usize.max) :
    (s.all >>= history.Commands.load >>= history.Commands.current) = s.current := by
  obtain ⟨v, all, vals⟩ := allCommands s fit
  obtain ⟨t, load, items⟩ := loadCommands v
  simp [all, load, current, items, vals]

namespace Example

private def older : proto.message.Command :=
  ⟨1#u64, some 2#u64, some 4#u64, some 0#i32⟩
private def newer : proto.message.Command :=
  ⟨5#u64, some 6#u64, some 7#u64, some ((-1)#i32)⟩
private def prompt : proto.message.Command := ⟨9#u64, none, none, none⟩

theorem selection :
    (history.Commands.load (.from [older, newer, prompt] (by scalar_tac)) >>=
      history.Commands.current) = ok (some newer) ∧
    (history.Commands.load (.from [prompt] (by scalar_tac)) >>= history.Commands.current) =
      ok none := by
  simp [history.Commands.load, alloc.collections.vec_deque.VecDeque.Insts.CoreConvertFromVec.from,
    current, older, newer, prompt]

end Example

end History

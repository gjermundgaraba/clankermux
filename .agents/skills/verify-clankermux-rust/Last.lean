import V2.Last
import PagesView
open Aeneas Aeneas.Std Result entry entry.last
namespace Last

def commands (s : history.Commands) := s.list.items.map Pages.command

open alloc.collections.vec_deque.iter.Iter.Insts
open history.Commands.current.closure.Insts
open core.iter.adapters.rev.Rev.Insts

theorem current (s : history.Commands) :
    s.current = ok (s.list.items.reverse.find? (·.output.isSome)) := by
  simp only [history.Commands.current, alloc.collections.vec_deque.VecDeque.iter, bind_ok,
    core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
  generalize s.list.items = xs
  induction xs using List.reverseRecOn <;>
    rw [CoreIterTraitsIteratorIterator.find.eq_1] <;>
    simp [CoreIterTraitsIteratorIterator.next, CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
      CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back]
  case nil => rfl
  case append_singleton xs c ih =>
    cases h : c.output.isSome <;>
      simp [CoreOpsFunctionFnMutTupleShared1Shared0CommandBool.call_mut,
        core.option.Option.is_some, h]
    · simpa using ih
    · rfl

theorem selected (s : history.Commands) :
    ∃ c, s.current = ok c ∧ c.map Pages.command = V2.Command.current (commands s) ∧
      ∀ a, c = some a → a.output.isSome := by
  refine ⟨_, current s, ?_, fun _ h => ?_⟩
  · simp only [commands, V2.Command.current, ← List.map_reverse, List.find?_map]
    simp [Function.comp_def, Pages.command]
  · exact List.find?_some (p := fun c : proto.message.Command => c.output.isSome) h

def Refines (s : Session) (source : V2.Last.Source) : Prop :=
  match V2.Last.select (commands s.commands) source with
  | .ok (xs, gone) => ∃ v, last_command_bytes s = ok (.Ok (v, gone)) ∧ v.val.map StreamProof.byte = xs
  | .error e => e = .scopeUnavailable ∧ ∃ msg, last_command_bytes s = ok (.Err (.ScopeUnavailable, msg))

private theorem missing (s : Session) (source : V2.Last.Source)
    (run : s.commands.current = ok none) (none : V2.Command.current (commands s.commands) = Option.none) :
    Refines s source := by
  simp [Refines, V2.Last.select, none, last_command_bytes, run, core.option.Option.ok_or_else,
    last_command_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
    unavailable, core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parked (cs : history.Commands) (p : Parked) : Refines ⟨cs, .Parked p⟩ .parked := by
  obtain ⟨c, run, spec, marked⟩ := selected cs
  cases c with
  | none => exact missing _ _ run spec.symm
  | some c =>
    have found := marked c rfl
    obtain ⟨i, out⟩ := Option.isSome_iff_exists.mp found
    simp [Refines, V2.Last.select, ← spec, Pages.command, out, last_command_bytes, run, core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.expect, V2.Last.slice]

private theorem range {s c l xs ms} (r : Reachable c l xs ms s)
    (fit : UScalar.inBounds .U64 xs.length) (cut : Nat) (output stop : Std.U64) :
    let start := core.cmp.impls.OrdU64.max output s.start
    ∃ v, (do
      let bytes ← (withSplit s cut).read start stop
      core.option.Option.unwrap_or_default (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) bytes) = ok v ∧
      (v.val.map StreamProof.byte, decide (start > output)) =
        V2.Last.slice (.live (StreamProof.history xs ms) c.val) output.val (some stop.val) := by
  let start := core.cmp.impls.OrdU64.max output s.start
  have av : start.val = max output.val (xs.length - c.val) := by
    rw [← (byteCursors r).2.1]
    simp [start, core.cmp.impls.OrdU64.max]
    split <;> omega
  have read := ownedRead r fit cut start stop
  dsimp only
  split at read
  · have empty : xs.drop start.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [read]
    simp [(byteCursors r).2.1, core.option.Option.unwrap_or_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, V2.Last.slice, StreamProof.history,
      ← av, ← List.map_drop, empty]
    omega
  · obtain ⟨v, read, items⟩ := read
    rw [read]
    simp [(byteCursors r).2.1, core.option.Option.unwrap_or_default, items, V2.Last.slice,
      StreamProof.history, av, List.map_drop, List.map_take]

theorem live {s c l xs ms} (r : Reachable c l xs ms s) (fit : UScalar.inBounds .U64 xs.length)
    (cut : Nat) (cs : history.Commands) :
    Refines ⟨cs, .Live ⟨withSplit s cut⟩⟩ (.live (StreamProof.history xs ms) c.val) := by
  obtain ⟨cmd, run, spec, marked⟩ := selected cs
  cases cmd with
  | none => exact missing _ _ run spec.symm
  | some cmd =>
    obtain ⟨out, h⟩ := Option.isSome_iff_exists.mp (marked cmd rfl)
    let stop := cmd.end.getD (UScalar.ofNatCore xs.length fit)
    obtain ⟨v, read, pair⟩ := range r fit cut out stop
    have endPos : stop.val = (cmd.end.map (·.val)).getD xs.length := by
      cases e : cmd.end <;> simp [stop, e]
    have offset : (withSplit s cut).offset = ok (UScalar.ofNatCore xs.length fit) := by
      exact (byteCursors r).2.2.trans (checkedMk fit)
    have finish : core.option.Option.unwrap_or_else
        last_command_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 cmd.end (withSplit s cut) = ok stop := by
      cases e : cmd.end <;> simp [core.option.Option.unwrap_or_else,
        last_command_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once, offset, stop, e]
    simp only [Refines, V2.Last.select, ← spec, Option.map_some, Pages.command, h, last_command_bytes, run,
      core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.option.Option.expect, finish, stream.Stream.retained_start, lift]
    rw [V2.Last.slice] at pair
    simp [StreamProof.history, endPos] at pair
    simp [V2.Last.slice, StreamProof.history]
    refine ⟨v, ?_, pair.1⟩
    rw [show (withSplit s cut).start = s.start from rfl]
    simp only [pair.2]
    rw [← Aeneas.Std.bind_assoc, read, bind_ok]

end Last

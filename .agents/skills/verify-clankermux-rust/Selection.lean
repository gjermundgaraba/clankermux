import AttentionProof
import ArmProof

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open core.iter.adapters
namespace Wait
noncomputable section

def Keyed (s : Records) := ProgramProof.Keyed (asTable s).by_id

theorem recordProjection (r : StatusRecord) :
    ProgramProof.record (asStatus r) = Pages.record r := by
  rcases r with ⟨id, state, kind, app, title, msg, progress, time, seen⟩
  cases state <;> rfl

theorem statusClone (r : StatusRecord) :
    StatusRecord.Insts.CoreCloneClone.clone r = ok r := by
  have string (v : Option String) :
      entry.core.option.Option.Insts.CoreCloneClone.clone alloc.string.String.Insts.CoreCloneClone v = ok v := by
    cases v <;> simp [entry.core.option.Option.Insts.CoreCloneClone.clone,
      alloc.string.String.Insts.CoreCloneClone.clone]
  have progress (v : Option Std.U8) :
      entry.core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU8 v = ok v := by
    cases v <;> simp [entry.core.option.Option.Insts.CoreCloneClone.clone]
  have seen (v : Option Bool) :
      entry.core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneBool v = ok v := by
    cases v <;> simp [entry.core.option.Option.Insts.CoreCloneClone.clone]
  simp only [StatusRecord.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone,
    ProgramState.Insts.CoreCloneClone.clone, string, progress, seen, bind_ok]

private theorem states (xs : List ProgramState) (state : ProgramState) :
    xs.anyM (ProgramState.Insts.CoreCmpPartialEqProgramState.eq state) =
      ok ((xs.map Pages.program).contains (Pages.program state)) := by
  have eq (x y : ProgramState) : ProgramState.Insts.CoreCmpPartialEqProgramState.eq x y =
      ok (Pages.program y == Pages.program x) := by
    cases x <;> cases y <;>
      simp [Pages.program, ProgramState.Insts.CoreCmpPartialEqProgramState.eq, ProgramState.read_discriminant]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases found : Pages.program state = Pages.program x
    · simp [eq, found]; rfl
    · have no : (Pages.program x == Pages.program state) = false := by simp [Ne.symm found]
      simp [eq, ih, found, no]

abbrev wanted := Waiter.fallback.closure_1.Insts.CoreOpsFunctionFnTupleShared2StatusRecordBool
abbrev StatusFilter := alloc.vec.Vec ProgramState × Option String

def accepts (s : StatusFilter) (r : StatusRecord) : Bool :=
  (s.1.val.map Pages.program).contains (Pages.program r.state) && s.2.all (· == r.id)

theorem testStatus (s : StatusFilter) (r : StatusRecord) :
    Waiter.fallback.closure_1.Insts.CoreOpsFunctionFnTupleShared2StatusRecordBool.call s r = ok (accepts s r) := by
  obtain ⟨xs,id⟩ := s
  cases id <;> simp [accepts,
    Waiter.fallback.closure_1.Insts.CoreOpsFunctionFnTupleShared2StatusRecordBool.call,
    Waiter.fallback.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StringBool.call_once,
    entry.core.option.Option.as_ref, core.option.Option.is_none_or, statuscheck.core.option.Option.is_none_or,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq, core.slice.Slice.contains,
    alloc.vec.Vec.deref, states]
  all_goals split <;> simp_all


abbrev Pair := StatusRecord × Std.U64
abbrev iterValues :=
  alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV String Pair
abbrev filterWaiting :=
  Records.resolved_since.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool wanted
abbrev statusIter := core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iterValues filterWaiting
abbrev resolveWaiting :=
  Records.resolved_since.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64StatusRecord wanted

def eligible (since : Std.U64) (s : StatusFilter) (p : Pair) :=
  decide (p.2.val > since.val) && accepts s p.1

theorem picks (since : Std.U64) (s : StatusFilter) (xs : List Pair) :
    ∃ rest, statusIter.next ⟨xs,since,s⟩ = ok (xs.find? (eligible since s),rest) := by
  change ∃ rest, core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
    iterValues filterWaiting (xs, since, s) = _
  induction xs with
  | nil =>
    rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
    exact ⟨([],since,s), by simp [iterValues,
      alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]⟩
  | cons p xs ih =>
    obtain ⟨r,t⟩ := p
    obtain ⟨⟨rest, tick, states, id⟩, ih⟩ := ih
    simp only [List.find?_cons]
    rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
    simp only [iterValues, filterWaiting,
      alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next,
      Records.resolved_since.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool.call_mut,
      List.head?_cons, List.tail_cons, bind_ok, eligible, Records.resolved_since.closure, Waiter.fallback.closure_1]
    by_cases later : since.val < t.val
    · simp [later]
      erw [testStatus]
      cases good : accepts s r
      · exact ⟨rest, tick, states, id, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ih⟩
      · exact ⟨xs, since, s.1, s.2, by simp⟩
    · simp [later]
      exact ⟨rest, tick, states, id, ih⟩

def app (records : Records) (p : Pair) := { p.1 with app := V2.Program.app (ProgramProof.table (asTable records)).rows (Pages.record p.1) }

def reports (records : Records) : List V2.Reported :=
  records.by_id.map fun p => ⟨Pages.record (app records p.2), p.2.2.val⟩

theorem selection (records : Records) (key : Keyed records) (since : Std.U64) (s : StatusFilter) :
    ∃ it rest, Records.resolved_since wanted records since s = ok it ∧
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next statusIter resolveWaiting it =
        ok ((((records.by_id.map Prod.snd).find? (eligible since s)).map (app records)), rest) := by
  obtain ⟨rest,pick⟩ := picks since s (records.by_id.map Prod.snd)
  simp only [Records.resolved_since, entry.alloc.collections.btree.map.BTreeMap.values,
    _root_.alloc.collections.btree.map.BTreeMap.values, core.iter.traits.iterator.Iterator.filter.default,
    core.iter.traits.iterator.Iterator.map.default,
    bind_ok, ok.injEq, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next]
  simp only [exists_and_left]
  refine ⟨_, rfl, ?_⟩
  change core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
      iterValues filterWaiting _ = _ at pick
  erw [pick]
  simp only [bind_ok]
  cases (records.by_id.map Prod.snd).find? (eligible since s) with
  | none => exact ⟨⟨rest,records⟩, by simp⟩
  | some p =>
    obtain ⟨r,t⟩ := p
    simp [Records.resolved_since.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64StatusRecord.call_mut,
      plain.decision.Records.app, AttentionProof.app _ key, recordProjection, statusClone, app,
      Records.resolved_since.closure_1]

end
end Wait

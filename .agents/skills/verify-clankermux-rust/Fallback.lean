import Outcome

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

def firstRecord (records : Records) (tick : Std.U64) (s : Option StatusFilter) : Option StatusRecord :=
  s.bind fun f => ((records.by_id.map Prod.snd).find? (eligible tick f)).map (app records)

theorem statusSpec {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (records : Records) :
    (firstRecord records w.status_since w.facts.status).map Pages.record = V2.Wait.status v (reports records) := by
  obtain ⟨⟨_,_,_,status,_⟩,_,tick,_⟩ := armed
  unfold firstRecord V2.Wait.status
  rw [← status, ← tick]
  cases w.facts.status with
  | none => rfl
  | some f =>
    simp [reports, List.find?_map, Function.comp_def, eligible, accepts, app, Pages.record,
      Bool.and_assoc, Option.bind_eq_bind]
    generalize List.find? _ records.by_id = result
    cases result <;> rfl

noncomputable abbrev queueIterator :=
  alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Std.U64
noncomputable abbrev afterPrompt :=
  Waiter.fallback.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U64Bool

def beyond (w : Waiter) (xs : List Std.U64) := xs.find? (fun n => w.after.offset.val < n.val)

theorem prompt (w : Waiter) (xs : List Std.U64) :
    ∃ rest, core.iter.traits.iterator.Iterator.find.default queueIterator afterPrompt xs w =
      ok (beyond w xs, rest) := by
  induction xs with
  | nil =>
    rw [core.iter.traits.iterator.Iterator.find.default.eq_1]
    exact ⟨[], by simp [beyond, queueIterator,
      alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]⟩
  | cons x xs ih =>
    rw [core.iter.traits.iterator.Iterator.find.default.eq_1]
    by_cases ok : w.after.offset.val < x.val
    · exact ⟨xs, by simp [beyond, ok, queueIterator,
        alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        Waiter.fallback.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U64Bool.call_mut]⟩
    · simpa [beyond, ok, queueIterator,
        alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        Waiter.fallback.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U64Bool.call_mut] using ih

def fallbackRest (w : Waiter) (s : Session) (pos : StreamCursor)
    (live : Option Live) (d : Option Int) : Outcome :=
  match firstRecord s.records w.status_since w.facts.status with
  | some r => .Ok (.Fired ⟨.Status,pos,none,none,some r⟩)
  | none => reason w s pos live d

def nextPrompt (w : Waiter) (live : Option Live) :=
  if w.facts.prompt then live.bind (fun l => beyond w l.prompts.items) else none

theorem fallback (w : Waiter) (s : Session) (key : Keyed s.records) (pos : StreamCursor) (live : Option Live)
    (d : Option Int) (current : s.cursor = ok pos) (body : s.live = ok live) :
    w.fallback s d =
      (match nextPrompt w live with
      | none => ok (fallbackRest w s pos live d)
      | some off => do
        let pos ← plain.decision.at s off
        ok (.Ok (.Fired ⟨.Prompt,pos,none,none,none⟩))) := by
  have rem := remaining w s pos live d current
  unfold Waiter.fallback
  rw [body, bind_ok]
  unfold nextPrompt
  split
  case' isTrue =>
    cases live
    case' some l =>
      obtain ⟨rest, found⟩ := prompt w l.prompts.items
      simp only [alloc.collections.vec_deque.VecDeque.iter, bind_ok, Option.bind_some]
      erw [found, bind_ok]
      cases beyond w l.prompts.items
      case some => simp [plain.decision.fired]
  all_goals
    simp only [Option.bind_none, Aeneas.Std.uncurry, fallbackRest, firstRecord]
    cases w.facts.status with
    | none => exact rem
    | some s' =>
      obtain ⟨states,id⟩ := s'
      obtain ⟨it,rest,resolved,selected⟩ := selection s.records key w.status_since (states,id)
      simp only [Option.bind_some]
      erw [resolved, bind_ok, selected, bind_ok]
      cases ((s.records.by_id.map Prod.snd).find? (eligible w.status_since (states,id))).map
        (app s.records) with
      | none => exact rem
      | some r => simp [current, plain.decision.fired]

end Wait

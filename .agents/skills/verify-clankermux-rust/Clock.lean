import Resolve
import Selection

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
namespace Wait

theorem latest (a b : Int) :
    core.cmp.Ord.max.trait_default tokio.time.instant.Instant.Insts.CoreCmpOrd a b =
      ok (max a b) := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, tokio.time.instant.Instant.Insts.CoreCmpPartialOrdInstant.partial_cmp]
  split <;> simp_all [Int.compare_eq_lt]
  exact Int.le_of_lt ‹_›

theorem elapsed (a b : Int) :
    core.cmp.PartialOrd.ge.trait_default tokio.time.instant.Instant.Insts.CoreCmpPartialOrdInstant a b =
      ok (decide (b ≤ a)) := by
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, tokio.time.instant.Instant.Insts.CoreCmpPartialOrdInstant.partial_cmp,
    Int.compare_eq_gt]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def earlier : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

theorem recheck (q d : Option Int) :
    (do
      let ii ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (Array.make 2#usize [q, d])
      let f ← core.iter.traits.iterator.Iterator.flatten.default
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (Option Int) 2#usize)
        (core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Int) ii
      core.iter.traits.iterator.Iterator.min.default
        (core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator
          (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (Option Int) 2#usize)
          (core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Int)
          (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator Int))
        tokio.time.instant.Instant.Insts.CoreCmpOrd f) = ok (earlier q d) := by
  have pureInt (n : Int) : (pure n : Result Int) = ok n := rfl
  cases q <;> cases d <;>
    simp [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      core.iter.traits.iterator.Iterator.flatten.default, core.iter.traits.iterator.Iterator.min.default,
      tokio.time.instant.Instant.Insts.CoreCmpOrd.cmp, earlier, pureInt]
  split <;> simp_all [Int.compare_eq_gt]; omega

def afterNs (start : Int) (ns : Option Nat) := ns.map (fun n => start + (n : Int))

theorem quietDue (w : Waiter) (live : Option Live) :
    (do
      let o ← core.option.Option.zip w.facts.quiet live
      core.option.Option.map
        Waiter.fallback.closure_2.closure.Insts.CoreOpsFunctionFnOnceTuplePairDurationShared5LiveInstant o w)
    = ok (live.bind fun l => afterNs (max w.started l.last_output) w.facts.quiet) := by
  cases live <;> cases h : w.facts.quiet <;>
    simp [afterNs, core.option.Option.zip, core.option.Option.map,
      Waiter.fallback.closure_2.closure.Insts.CoreOpsFunctionFnOnceTuplePairDurationShared5LiveInstant.call_once,
      latest, tokio.time.instant.Instant.Insts.CoreOpsArithAddDurationInstant.add]

theorem lifting (now : Nat) (a : Int) (ms : Option Nat) (bound : 0 ≤ (now : Int) + a) :
    (afterNs a (ms.map (1000000 * ·))).map (instant now) = V2.Wait.due (instant now a) ms := by
  cases ms <;> simp [afterNs, instant, V2.Wait.due]; omega

theorem liftingMax (now : Nat) (a b : Int) :
    instant now (max a b) = max (instant now a) (instant now b) := by
  unfold instant
  omega

theorem liftingMin (now : Nat) (q d : Option Int) :
    (earlier q d).map (instant now) = V2.Wait.earlier (q.map (instant now)) (d.map (instant now)) := by
  cases q <;> cases d <;> simp [earlier, instant, V2.Wait.earlier]; omega

theorem liftingDue (now : Nat) (d : Option Int) :
    d.any (· ≤ 0) = (d.map (instant now)).any (· ≤ now) := by
  cases d <;> simp [instant]

end Wait

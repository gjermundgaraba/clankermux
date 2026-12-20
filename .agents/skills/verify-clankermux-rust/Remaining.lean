import Clock

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)
namespace Wait

abbrev Outcome := core.result.Result Check (ErrorCode × String)
abbrev Session := plain.decision.Session

def timer (pos : StreamCursor) (wake : Nat) (q d : Option Int) : Outcome :=
  if q.any (· ≤ 0) then .Ok (.Fired ⟨.Quiet,pos,none,none,none⟩)
  else if d.any (· ≤ 0) then .Ok (.Fired ⟨.Timeout,pos,none,none,none⟩)
  else .Ok (.Pending wake (earlier q d))

def reason (w : Waiter) (s : Session) (pos : StreamCursor) (live : Option Live)
    (d : Option Int) : Outcome :=
  let ended := s.exited_at.isSome || live.isNone
  if ended && w.facts.exited then .Ok (.Fired ⟨.Exited,pos,s.exit,none,none⟩)
  else if ended && (w.facts.output.isSome || w.facts.prompt || w.facts.quiet.isSome)
    then .Err (.NotRunning,"")
  else timer pos s.wake (live.bind fun l => afterNs (max w.started l.last_output) w.facts.quiet) d

theorem cloneExit (e : Option Exit) :
    entry.core.option.Option.Insts.CoreCloneClone.clone Exit.Insts.CoreCloneClone e = ok e := by
  cases e <;> simp [entry.core.option.Option.Insts.CoreCloneClone.clone, exitCopies]

theorem testDue (q : Option Int) :
    core.option.Option.is_some_and
      Waiter.fallback.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleInstantBool q 0 =
      ok (q.any (· ≤ 0)) := by
  cases q <;> simp [core.option.Option.is_some_and,
    Waiter.fallback.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleInstantBool.call_once, elapsed]

theorem testTimeout (d : Option Int) :
    core.option.Option.is_some_and
      Waiter.fallback.closure_2.closure_2.Insts.CoreOpsFunctionFnOnceTupleInstantBool d 0 =
      ok (d.any (· ≤ 0)) := by
  cases d <;> simp [core.option.Option.is_some_and,
    Waiter.fallback.closure_2.closure_2.Insts.CoreOpsFunctionFnOnceTupleInstantBool.call_once, elapsed]

theorem computeQuiet (w : Waiter) (live : Option Live) :
    core.option.Option.map
        Waiter.fallback.closure_2.closure.Insts.CoreOpsFunctionFnOnceTuplePairDurationShared5LiveInstant
        ((w.facts.quiet).bind fun n => live.map (n, ·)) w =
    ok (live.bind fun l => afterNs (max w.started l.last_output) w.facts.quiet) := by
  simpa only [core.option.Option.zip, bind_ok] using quietDue w live

theorem pending (wake : Nat) (q d : Option Int) :
    (do
      let ii ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (Array.make 2#usize [q, d])
      let f ← core.iter.traits.iterator.Iterator.flatten.default
        (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (Option Int) 2#usize)
        (core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Int) ii
      let due ← core.iter.traits.iterator.Iterator.min.default
        (core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator
          (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (Option Int) 2#usize)
          (core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Int)
          (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator Int))
        tokio.time.instant.Instant.Insts.CoreCmpOrd f
      ok (core.result.Result.Ok (Check.Pending wake due) : Outcome)) =
    ok (.Ok (.Pending wake (earlier q d))) := by
  have wrapped := congrArg (fun ans => do
    let due ← ans
    ok (core.result.Result.Ok (Check.Pending wake due) : Outcome)) (recheck q d)
  simpa only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] using wrapped


set_option maxHeartbeats 2000000 in
theorem remaining (w : Waiter) (s : Session) (pos : StreamCursor) (live : Option Live)
    (d : Option Int) (current : s.cursor = ok pos) :
    Waiter.fallback.closure_2.Insts.CoreOpsFunctionFnTupleResultCheckPairErrorCodeString.call
      (s,live,w,d) () = ok (reason w s pos live d) := by
  unfold Waiter.fallback.closure_2.Insts.CoreOpsFunctionFnTupleResultCheckPairErrorCodeString.call
  simp only [Aeneas.Std.uncurry, current, cloneExit, plain.decision.fired, tokio.time.instant.Instant.now,
    core.option.Option.zip, computeQuiet, testDue, testTimeout, alloc.sync.Arc.Insts.CoreCloneClone.clone,
    tokio.sync.notify.Notify.notified_owned, pending, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, bind_ok, reason, timer,
    core.option.Option.is_some, _root_.Aeneas.Std.core.option.Option.is_none]
  grind only

end Wait

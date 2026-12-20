import ArmProof
import V2.Decision

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
namespace Wait

abbrev Input := Option (Std.U64 × alloc.vec.Vec Std.U8)
abbrev Found := Option (Std.Usize × Std.Usize)

def update (w : Waiter) (s : plain.Search) : Waiter :=
  { w with scanned := s.scanned, plain := s.plain }

def positions (s : plain.Search) : plain.Waiter := ⟨s.scanned, s.plain⟩

theorem scan (w : Waiter) (input : Input) :
    w.scan input = (do
      let (found, next) ← (search w).scan input
      ok (found, update w next)) := by
  rcases input with _|⟨atPos, bytes⟩ <;> cases h : w.facts.output <;>
    simp [search, plain.Search.scan, Waiter.scan, update, h, entry.core.option.Option.as_ref,
      entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.unwrap_or,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, lift]
  all_goals
    repeat' (apply congrArg (Aeneas.Std.bind _); funext x)
    rcases x with ⟨(_|found), p⟩ <;> simp

theorem removed {s : plain.decision.Session} (gone : s.removed = true)
    {w : Waiter} {pass : Observation} {found : Found} {next : plain.Search}
    (done : (search w).scan pass.output = ok (found, next)) :
    ∃ msg, w.resolve s pass = ok (.Err (.NoSuchSession, msg), update w next) := by
  refine ⟨"", ?_⟩
  simp [Waiter.resolve, scan, done, gone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    std.sync.poison.mutex.Mutex.lock, core.result.Result.unwrap,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
    entry.core.hint.must_use, core.fmt.rt.Argument, core.fmt.Arguments]

theorem miss {s : plain.decision.Session} (kept : s.removed = false)
    {w : Waiter} {pass : Observation} {next : plain.Search}
    (done : (search w).scan pass.output = ok (none, next)) :
    w.resolve s pass = ok (pass.fallback, update w next) := by
  simp [Waiter.resolve, scan, done, kept, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    std.sync.poison.mutex.Mutex.lock, core.result.Result.unwrap,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref]

theorem textSlice (bytes : alloc.vec.Vec Std.U8) (i j : Std.Usize)
    (ordered : i.val ≤ j.val) (fits : j.val ≤ bytes.val.length) :
    ∃ text, (do
      let part ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨i,j⟩
      let value ← alloc.string.String.from_utf8_lossy part
      alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString value) = ok text ∧
      text = V2.lossy (((bytes.val.map byte).drop i.val).take (j.val - i.val)) := by
  have step := alloc.vec.Vec.index_Range_spec bytes ⟨i,j⟩ (by scalar_tac) fits
  generalize h : alloc.vec.Vec.index _ _ _ = result at step ⊢
  cases result <;> simp_all [alloc.string.String.from_utf8_lossy, alloc.borrow.Cow.into_owned,
    List.slice, List.map_take, List.map_drop]
  rfl

theorem hit {s : plain.decision.Session} (kept : s.removed = false)
    {w : Waiter} {pass : Observation} {next : plain.Search} {i j : Std.Usize}
    (done : (search w).scan pass.output = ok (some (i,j), next)) :
    w.resolve s pass = (do
      let (offset, stop) ← (positions next).resolve i j
      let cursor ← plain.decision.at s stop
      let text ← (do
        let part ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          next.plain.bytes ⟨i,j⟩
        let value ← alloc.string.String.from_utf8_lossy part
        alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString value)
      ok (.Ok (.Fired ⟨.Matched, cursor, none, some ⟨text, offset⟩, none⟩), update w next)) := by
  simp [Waiter.resolve, scan, done, kept, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    std.sync.poison.mutex.Mutex.lock, core.result.Result.unwrap,
    std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
    update, plain.Waiter.resolve, positions, core.mem.drop, plain.decision.fired]
  by_cases h : i.val < j.val <;> simp [h]

theorem liveMatch {s : plain.decision.Session} {live : Live} (body : s.body = .Live live)
    {c l xs ms} (r : Reachable c l xs ms live.stream) (kept : s.removed = false)
    {w : Waiter} {pass : Observation} {next : plain.Search} {i j : Std.Usize}
    (done : (search w).scan pass.output = ok (some (i,j), next))
    {raw} (valid : Writer next.plain raw next.scanned)
    (ordered : i.val ≤ j.val) (fits : j.val ≤ next.plain.bytes.val.length) :
    let window := view (positions next) raw
    ∃ pos text offset, w.resolve s pass =
        ok (.Ok (.Fired ⟨.Matched, pos, none, some ⟨text, offset⟩, none⟩), update w next) ∧
      ∀ sample, V2.Wait.resolve sample window (some (i.val,j.val)) false
        (V2.Wait.markerAt (StreamProof.history xs ms) c.val l.val) =
          .fired (.matched text offset.val) (StreamProof.cursor pos) := by
  obtain ⟨offset, stop, locateCall, coords⟩ := locate (w := positions next) valid i j ordered
    (by simpa only [view, positions, List.length_map] using fits)
  obtain ⟨pos, lookup, cursor⟩ := livePosition r s live body rfl stop
  obtain ⟨text, convert, eq⟩ := textSlice next.plain.bytes i j ordered fits
  refine ⟨pos, text, offset, ?_, ?_⟩
  · simp only [hit kept done, locateCall, bind_ok, convert]
    simp [lookup]
  · intro sample
    rw [V2.Wait.wins, V2.Wait.matchAt, ← coords, eq, cursor]
    rfl

end Wait

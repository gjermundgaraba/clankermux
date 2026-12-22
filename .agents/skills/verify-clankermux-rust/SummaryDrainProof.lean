import SummaryDrain.Funs
import PublicationSources

open Aeneas Aeneas.Std Result ControlFlow summary_drain
open alloc.collections.vec_deque alloc.vec.into_iter IteratorProof
open entry.proto.message (Event)

namespace SummaryDrain

def event : DrainEvent → Event
  | .SessionCreated s => .SessionCreated s
  | .SessionChanged s => .SessionChanged s
  | .SessionExited s => .SessionExited s
  | .SessionRemoved id => .SessionRemoved id
  | .ProgramStatusChanged id r why => .ProgramStatusChanged id r why
  | .ProgramStatusRemoved id ids why => .ProgramStatusRemoved id ids why
  | .Bell id => .Bell id
  | .Notification id title body => .Notification id title body
  | .Progress id state n => .Progress id state n
  | .CommandStarted id offset => .CommandStarted id offset
  | .CommandEnded id offset code => .CommandEnded id offset code
  | .AttachmentOpened id channel peer ro => .AttachmentOpened id channel peer ro
  | .AttachmentClosed id channel why => .AttachmentClosed id channel why

theorem eventBijective : Function.Injective event ∧ Function.Surjective event := by
  constructor
  · intro a b same
    cases a <;> cases b <;> simp_all [event]
  · intro e
    cases e <;> first
      | exact ⟨.SessionCreated _, rfl⟩ | exact ⟨.SessionChanged _, rfl⟩ | exact ⟨.SessionExited _, rfl⟩
      | exact ⟨.SessionRemoved _, rfl⟩ | exact ⟨.ProgramStatusChanged _ _ _, rfl⟩
      | exact ⟨.ProgramStatusRemoved _ _ _, rfl⟩ | exact ⟨.Bell _, rfl⟩
      | exact ⟨.Notification _ _ _, rfl⟩ | exact ⟨.Progress _ _ _, rfl⟩
      | exact ⟨.CommandStarted _ _, rfl⟩ | exact ⟨.CommandEnded _ _ _, rfl⟩
      | exact ⟨.AttachmentOpened _ _ _ _, rfl⟩ | exact ⟨.AttachmentClosed _ _ _, rfl⟩

def queuedSummary : Event → Bool
  | .SessionChanged _ => true
  | _ => false

inductive Seen where
  | summary (source position : Nat) (event : Event)
  | raw (event : Event)
  | park (source : Nat)

def seen : DrainStep → Seen
  | .Summary source position e => .summary source.val position.val (event e)
  | .Raw e => .raw (event e)
  | .Park source => .park source.val

def log (r : Registry) := r.steps.items.map seen

def count (events : List Event) (tail : Option Event) : Nat :=
  events.countP queuedSummary + tail.toList.length

def number (source : Nat) : Nat → List Event → List Seen
  | _, [] => []
  | n, e :: es =>
    if queuedSummary e then .summary source (n + 1) e :: number source (n + 1) es
    else .raw e :: number source n es

def last (source before : Nat) (events : List Event) (tail : Option Event) : List Seen :=
  tail.toList.map (.summary source (before + count events tail))

def summary : Seen → Option (Nat × Nat × Event)
  | .summary source position e => some (source, position, e)
  | _ => none

theorem numbered (source before : Nat) (events : List Event) :
    (number source before events).filterMap summary =
      ((List.range' (before + 1) (events.countP queuedSummary)).zip
        (events.filter queuedSummary)).map (fun x => (source, x.1, x.2)) := by
  induction events generalizing before with
  | nil => rfl
  | cons e es ih =>
    by_cases h : queuedSummary e
    · simp [number, h, summary, ih, List.range'_succ]
    · have rest := ih before
      simp only [number, h, Bool.false_eq_true, ite_false, List.filterMap_cons, summary, rest]
      simp [h]

theorem positions (source before : Nat) (events : List Event) (tail : Option Event) :
    let sent := (number source before events ++ last source before events tail).filterMap summary
    sent.map (·.1) = List.replicate (count events tail) source ∧
      sent.map (·.2.1) = List.range' (before + 1) (count events tail) ∧
      sent.map (·.2.2) = events.filter queuedSummary ++ tail.toList := by
  have size : (List.range' (before + 1) (events.countP queuedSummary)).length =
      (events.filter queuedSummary).length := by simp [List.countP_eq_length_filter]
  intro sent
  have shape : sent = ((List.range' (before + 1) (events.countP queuedSummary)).zip
      (events.filter queuedSummary)).map (fun x => (source, x.1, x.2)) ++
      tail.toList.map (fun e => (source, before + count events tail, e)) := by
    cases tail <;> simp [sent, numbered, last, summary]
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · cases tail <;> simp [count, Function.comp_def, List.countP_eq_length_filter, List.map_const',
      List.replicate_succ']
  · cases tail <;> simp [count, Function.comp_def, List.map_fst_zip (Nat.le_of_eq size),
      List.range'_concat, Nat.add_comm, Nat.add_left_comm]
  · cases tail <;> simp [Function.comp_def, List.map_snd_zip (Nat.le_of_eq size.symm)]

theorem order (source before : Nat) (events : List Event) :
    (number source before events).map (fun s => match s with
      | .summary _ _ e => some e | .raw e => some e | .park _ => none) = events.map some := by
  induction events generalizing before with
  | nil => rfl
  | cons e es ih => by_cases h : queuedSummary e <;> simp [number, h, ih]

private theorem addOne (n : Std.U64) :
    if n.val + 1 ≤ Std.U64.max then ∃ m : Std.U64, n + 1#u64 = ok m ∧ m.val = n.val + 1
    else ∃ e, n + 1#u64 = fail e := by
  split
  · rename_i fits
    obtain ⟨m, run, value⟩ := specResult (UScalar.add_spec (x := n) (y := 1#u64) (by simpa using fits))
    exact ⟨m, run, by simpa using value⟩
  · rename_i high
    refine ⟨.integerOverflow, ?_⟩
    change UScalar.tryMk .U64 (n.val + 1) = _
    have : ¬ n.val + 1 < 18446744073709551616 := by scalar_tac
    simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, this]

private theorem countStep (s : Slice DrainEvent) (i : Nat) (n : Std.U64) (h : i < s.val.length) :
    Session.drain_loop ⟨s, i⟩ n =
      if queuedSummary (event s.val[i]) then do
        let m ← n + 1#u64
        Session.drain_loop ⟨s, i + 1⟩ m
      else Session.drain_loop ⟨s, i + 1⟩ n := by
  have next : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, h]; rfl
  conv_lhs => rw [Session.drain_loop, loop.eq_1]
  simp only [Session.drain_loop.body, next, bind_ok]
  cases s.val[i] <;> simp [event, queuedSummary, Session.drain_loop, Session.drain_loop.body]

private theorem counting (s : Slice DrainEvent) (i : Nat) (n : Std.U64) :
    let total := n.val + ((s.val.drop i).map event).countP queuedSummary
    if total ≤ Std.U64.max then ∃ m, Session.drain_loop ⟨s, i⟩ n = ok m ∧ m.val = total
    else ∃ e, Session.drain_loop ⟨s, i⟩ n = fail e := by
  intro total
  by_cases h : i < s.val.length
  · have split := List.drop_eq_getElem_cons h
    have next := fun k => counting s (i + 1) k
    rw [countStep s i n h]
    by_cases summary : queuedSummary (event s.val[i])
    · have size : total = n.val + 1 + ((s.val.drop (i + 1)).map event).countP queuedSummary := by
        simp only [total, split, List.map_cons, List.countP_cons, summary, ite_true]; omega
      have plus := addOne n
      by_cases room : n.val + 1 ≤ Std.U64.max
      · rw [ite_eq_left room] at plus
        obtain ⟨m, run, value⟩ := plus
        simpa only [summary, ite_true, run, bind_ok, size, value] using next m
      · rw [ite_eq_right room] at plus
        obtain ⟨e, run⟩ := plus
        rw [ite_eq_right (by omega)]
        exact ⟨e, by rw [ite_eq_left summary, run]; simp⟩
    · have size : total = n.val + ((s.val.drop (i + 1)).map event).countP queuedSummary := by
        simp only [total, split, List.map_cons, List.countP_cons, summary, Bool.false_eq_true, ite_false,
          Nat.add_zero]
      rw [ite_eq_right summary, size]
      exact next n
  · have small : total = n.val := by simp [total, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
    have bound := n.hBounds
    rw [ite_eq_left (by scalar_tac)]
    refine ⟨n, ?_, small.symm⟩
    rw [Session.drain_loop, loop.eq_1]
    simp [Session.drain_loop.body, core.slice.iter.IteratorSliceIter.next, h]
termination_by s.val.length - i

theorem capture (s : Session) (source : Std.U64) (tail : Option DrainEvent) :
    let total := count (s.events.val.map event) (tail.map event)
    if s.issued.val + total ≤ Std.U64.max then
      ∃ after, s.drain source tail =
          ok (⟨source, s.events, s.issued, tail⟩, ⟨alloc.vec.Vec.new DrainEvent, after⟩) ∧
        after.val = s.issued.val + total
    else ∃ e, s.drain source tail = fail e := by
  intro total
  obtain ⟨first, begin⟩ : ∃ n, n = core.convert.num.FromU64Bool.from (core.option.Option.is_some tail) :=
    ⟨_, rfl⟩
  have value : first.val = tail.toList.length := by
    rw [begin]
    cases tail <;> simp [core.option.Option.is_some, core.convert.num.FromU64Bool.from]
  have counted := counting s.events.deref 0 first
  have size : first.val + ((s.events.deref.val.drop 0).map event).countP queuedSummary = total := by
    cases tail <;> simp [total, count, value, alloc.vec.Vec.deref, alloc.vec.Vec.val, Nat.add_comm]
  rw [size] at counted
  have unfoldDrain : s.drain source tail = (do
      let n ← Session.drain_loop ⟨s.events.deref, 0⟩ first
      let i ← core.option.Option.expect (U64.checked_add s.issued n) (toStr "capture overflow")
      ok (⟨source, s.events, s.issued, tail⟩, ⟨alloc.vec.Vec.new DrainEvent, i⟩)) := by
    simp [Session.drain, Session.take_events, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, lift, begin,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
  rw [unfoldDrain]
  by_cases representable : total ≤ Std.U64.max
  · rw [ite_eq_left representable] at counted
    obtain ⟨n, run, amount⟩ := counted
    have add := core.num.checked_add_UScalar_bv_spec s.issued n
    rw [run, bind_ok]
    cases sum : U64.checked_add s.issued n with
    | none =>
      have : ¬ s.issued.val + total ≤ Std.U64.max := by
        simp only [U64.checked_add] at sum
        rw [sum] at add; scalar_tac
      rw [ite_eq_right this]
      exact ⟨_, by simp [core.option.Option.expect]; rfl⟩
    | some after =>
      simp only [U64.checked_add] at sum
      rw [sum] at add
      have fits : s.issued.val + total ≤ Std.U64.max := by scalar_tac
      rw [ite_eq_left fits]
      exact ⟨after, by simp [core.option.Option.expect], by scalar_tac⟩
  · rw [ite_eq_right representable] at counted
    obtain ⟨e, run⟩ := counted
    rw [ite_eq_right (by omega), run]
    exact ⟨e, by simp⟩

def push (r : Registry) (step : DrainStep) : Registry :=
  ⟨{r.steps with items := r.steps.items ++ [step]}⟩

theorem logged (r : Registry) (step : DrainStep) : log (push r step) = log r ++ [seen step] := by
  simp [log, push]

private theorem publishStep (xs : IntoIter DrainEvent) (source : Std.U64) (r : Registry) (n : Std.U64)
    {e : DrainEvent} {es : List DrainEvent} (h : xs.val = e :: es) (le : es.length ≤ Std.Usize.max) :
    Drain.publish_with_loop xs source r n =
      if queuedSummary (event e) then do
        let m ← n + 1#u64
        Drain.publish_with_loop (iterOf es le) source (push r (.Summary source m e)) m
      else Drain.publish_with_loop (iterOf es le) source (push r (.Raw e)) n := by
  conv_lhs => rw [Drain.publish_with_loop, loop.eq_1]
  simp only [Drain.publish_with_loop.body, nextSome xs h le, bind_ok]
  cases e <;> simp [event, queuedSummary, Drain.publish_with_loop, Drain.publish_with_loop.body,
    Registry.publish_summary, Registry.emit, VecDeque.push_back, push]

private theorem consumed (xs : IntoIter DrainEvent) (source : Std.U64) (r : Registry) (n : Std.U64)
    (fits : n.val + (xs.val.map event).countP queuedSummary ≤ Std.U64.max) :
    ∃ out m, Drain.publish_with_loop xs source r n = ok (out, m) ∧
      m.val = n.val + (xs.val.map event).countP queuedSummary ∧
      log out = log r ++ number source.val n.val (xs.val.map event) := by
  cases h : xs.val with
  | nil =>
    refine ⟨r, n, ?_, rfl, by simp [number]⟩
    rw [Drain.publish_with_loop, loop.eq_1]
    simp [Drain.publish_with_loop.body, nextEmpty xs h]
  | cons e es =>
    have le : es.length ≤ Std.Usize.max := by
      have bound := (show alloc.vec.Vec DrainEvent from xs).slice.property
      change xs.val.length ≤ Std.Usize.max at bound
      rw [h] at bound; simp at bound; omega
    have rest : (iterOf es le).val = es := by simp [iterOf]
    rw [h] at fits
    have more := fun r n fits => consumed (iterOf es le) source r n fits
    simp only [rest] at more
    rw [publishStep xs source r n h le]
    by_cases summary : queuedSummary (event e)
    · have plus := addOne n
      simp only [List.map_cons, List.countP_cons, summary, ite_true] at fits ⊢
      rw [ite_eq_left (by omega)] at plus
      obtain ⟨m, run, value⟩ := plus
      obtain ⟨out, k, tail, last, written⟩ := more (push r (.Summary source m e)) m (by omega)
      refine ⟨out, k, by simpa only [run, bind_ok] using tail, by omega, ?_⟩
      rw [written, logged]
      simp [number, summary, seen, value]
    · simp only [List.map_cons, List.countP_cons, summary, Bool.false_eq_true, ite_false, Nat.add_zero] at fits ⊢
      obtain ⟨out, k, tail, last, written⟩ := more (push r (.Raw e)) n fits
      refine ⟨out, k, tail, last, ?_⟩
      rw [written, logged]
      simp [number, summary, seen]
termination_by xs.val.length
decreasing_by simp [iterOf, h]

theorem publishWith {T : Type} (f : core.ops.function.FnOnce T Registry Registry) (callback : T)
    (d : Drain) (r : Registry) :
    let events := d.events.val.map event
    let tail := d.tail.map event
    d.before.val + count events tail ≤ Std.U64.max →
      ∃ queued, log queued = log r ++ number d.source.val d.before.val events ∧
        ∀ next, f.call_once callback queued = ok next →
          ∃ out, d.publish_with f r callback = ok out ∧
            log out = log next ++ last d.source.val d.before.val events tail := by
  intro events tail fits
  have le : d.before.val + events.countP queuedSummary ≤ Std.U64.max := by
    unfold count at fits; omega
  obtain ⟨queued, n, run, position, written⟩ := consumed d.events d.source r d.before le
  refine ⟨queued, written, ?_⟩
  intro next boundary
  cases ending : d.tail with
  | none =>
    refine ⟨next, ?_, by simp [last, tail, ending]⟩
    rw [Drain.publish_with, intoIter, bind_ok, run, bind_ok]
    simp [boundary, ending]
  | some e =>
    have plus := addOne n
    have total : n.val + 1 = d.before.val + count events tail := by
      change n.val = d.before.val + events.countP queuedSummary at position
      simp [count, tail, ending]; omega
    rw [ite_eq_left (by omega)] at plus
    obtain ⟨m, add, value⟩ := plus
    refine ⟨push next (.Summary d.source m e), ?_, ?_⟩
    · rw [Drain.publish_with, intoIter, bind_ok, run, bind_ok]
      simp [boundary, ending, add, Registry.publish_summary,
        VecDeque.push_back, push]
    · have at_ : m.val = d.before.val + count events tail := by omega
      rw [logged]
      simp [last, seen, at_, tail, ending]

theorem publish (d : Drain) (r : Registry) :
    let events := d.events.val.map event
    let tail := d.tail.map event
    d.before.val + count events tail ≤ Std.U64.max →
      ∃ out, d.publish r = ok out ∧ log out = log r ++
        number d.source.val d.before.val events ++ last d.source.val d.before.val events tail := by
  intro events tail fits
  obtain ⟨queued, written, finish⟩ := publishWith
    Drain.publish.closure.Insts.CoreOpsFunctionFnOnceTupleRegistryRegistry () d r fits
  obtain ⟨out, run, all⟩ := finish queued rfl
  exact ⟨out, run, by rw [all, written]⟩

theorem change (d : Drain) : d.change = ok (match d.tail with
    | some (.SessionChanged row) => some row
    | _ => none) := by
  rcases h : d.tail with _ | e
  · simp [Drain.change, h]
  · cases e <;> simp [Drain.change, h]

theorem changes (s : Session) (source : Std.U64) (row : Option entry.proto.message.Session) :
    s.changes source row = s.drain source (row.map .SessionChanged) := by
  cases row <;> simp [Session.changes, core.option.Option.map,
    Session.changes.closure.Insts.CoreOpsFunctionFnOnceTupleSessionDrainEvent.call_once]

theorem label {T : Type} (r : Registry) (source : Std.U64) (s : Session) (result : T)
    (row : Option entry.proto.message.Session) (park : Bool) :
    let events := s.events.val.map event
    let tail := row.map Event.SessionChanged
    s.issued.val + count events tail ≤ Std.U64.max →
      ∃ out after, edit r source s result row park =
          ok (((result, row), out), ⟨alloc.vec.Vec.new DrainEvent, after⟩) ∧
        after.val = s.issued.val + count events tail ∧
        log out = log r ++ number source.val s.issued.val events ++
          (if park then [.park source.val] else []) ++ last source.val s.issued.val events tail := by
  intro events tail fits
  let direct := row.map DrainEvent.SessionChanged
  have same : direct.map event = tail := by cases row <;> rfl
  have reserved := capture s source direct
  rw [same] at reserved
  simp only at reserved
  rw [ite_eq_left fits] at reserved
  obtain ⟨after, run, issued⟩ := reserved
  let d : Drain := ⟨source, s.events, s.issued, direct⟩
  obtain ⟨queued, written, finish⟩ := publishWith
    (edit.closure.Insts.CoreOpsFunctionFnOnceTupleRegistryRegistry T) (park, source) d r
    (by simpa only [d, same] using fits)
  let next : Registry := if park then push queued (.Park source) else queued
  obtain ⟨out, sent, all⟩ := finish next (by
    cases park <;> simp [edit.closure.Insts.CoreOpsFunctionFnOnceTupleRegistryRegistry.call_once,
      Registry.park, VecDeque.push_back, next, push])
  refine ⟨out, after, ?_, issued, ?_⟩
  · have reply : d.change = ok row := by rw [change]; cases row <;> rfl
    have copied : core.option.OptionShared0T.cloned
        summary_drain.proto.message.Session.Insts.CoreCloneClone row = ok row := by
      cases row <;> simp [core.option.OptionShared0T.cloned, Pages.sessionCopy]
    rw [edit, changes, run, bind_ok]
    change Aeneas.Std.bind d.change _ = _
    rw [reply, bind_ok, copied, bind_ok, sent, bind_ok]
  · rw [all]
    simp only [d, same]
    congr 1
    cases park <;> simp [next, logged, written, seen, d, events]

theorem successive (s : Session) (source : Std.U64) (tail tail' : Option DrainEvent)
    (more : alloc.vec.Vec DrainEvent) :
    let one := count (s.events.val.map event) (tail.map event)
    let two := count (more.val.map event) (tail'.map event)
    s.issued.val + one + two ≤ Std.U64.max →
      ∃ d s' d' s'', s.drain source tail = ok (d, s') ∧
        {s' with events := more}.drain source tail' = ok (d', s'') ∧
        d'.before.val = d.before.val + one ∧ s''.issued.val = d'.before.val + two ∧
        List.range' (d.before.val + 1) one ++ List.range' (d'.before.val + 1) two =
          List.range' (s.issued.val + 1) (one + two) := by
  intro one two fits
  have a := capture s source tail
  simp only at a
  rw [ite_eq_left (by omega)] at a
  obtain ⟨n, run, value⟩ := a
  have b := capture ⟨more, n⟩ source tail'
  simp only at b
  rw [ite_eq_left (by omega)] at b
  obtain ⟨m, again, total⟩ := b
  refine ⟨_, _, _, _, run, again, value, total, ?_⟩
  simp only [value]
  rw [show s.issued.val + one + 1 = s.issued.val + 1 + one by omega, List.range'_append_1]

theorem offer (s : Session) (source : Std.U64) (tail : Option DrainEvent) (r : Registry) :
    let events := s.events.val.map event
    let direct := tail.map event
    s.issued.val + count events direct ≤ Std.U64.max →
      ∃ d s' out, s.drain source tail = ok (d, s') ∧ d.publish r = ok out ∧
        d.before = s.issued ∧ s'.issued.val = s.issued.val + count events direct ∧ s'.events.val = [] ∧
        log out = log r ++ number source.val s.issued.val events ++
          last source.val s.issued.val events direct := by
  intro events direct fits
  have reserved := capture s source tail
  simp only at reserved
  rw [ite_eq_left fits] at reserved
  obtain ⟨after, run, value⟩ := reserved
  obtain ⟨out, sent, all⟩ := publish ⟨source, s.events, s.issued, tail⟩ r fits
  exact ⟨_, _, out, run, sent, rfl, value, by simp, all⟩

theorem claim (s : Session) (source : Std.U64) (row : entry.proto.message.Session) (r : Registry) :
    let events := s.events.val.map event
    let tail := some (Event.SessionChanged row)
    s.issued.val + count events tail ≤ Std.U64.max →
      ∃ out next, summary_drain.claim r source s row true = ok (out, next) ∧
        next.events.val = [] ∧ next.issued.val = s.issued.val + count events tail ∧
        log out = log r ++ number source.val s.issued.val events ++
          [.summary source.val next.issued.val (.SessionChanged row)] := by
  intro events tail fits
  obtain ⟨d, next, out, reserved, sent, _, advance, empty, trace⟩ :=
    offer s source (some (.SessionChanged row)) r fits
  refine ⟨out, next, ?_, empty, advance, ?_⟩
  · simp [summary_drain.claim, changes, reserved, sent]
  · rw [advance]; exact trace

theorem unchanged (s : Session) (source : Std.U64) (row : entry.proto.message.Session) (r : Registry) :
    summary_drain.claim r source s row false = ok (r, s) := by rfl

namespace Example

private def row (label : String) : entry.proto.message.Session :=
  ⟨"t", label, .Running, .new _, "/", none, 80#u16, 24#u16, "", "", .Keep, "created",
    none, none, 0#u64, 0#u64, .new _, none, none, none, ⟨.Latest, none⟩⟩

private def ended : entry.proto.message.Session :=
  {row "new" with status := .Exited, exit := some (.Code 0#i32), exited_at := some "ended"}

private def waiting : Session :=
  ⟨.from [.Bell "t", .SessionChanged (row "old"), .CommandStarted "t" 3#u64] (by simp; scalar_tac), 5#u64⟩

private def empty : Registry := ⟨⟨[], 0⟩⟩

theorem renamed :
    ∃ out after, edit empty 9#u64 waiting () (some (row "new")) true =
        ok ((((), some (row "new")), out), after) ∧ after.issued.val = 7 ∧ after.events.val = [] ∧
      log out = [.raw (.Bell "t"), .summary 9 6 (.SessionChanged (row "old")),
        .raw (.CommandStarted "t" 3#u64), .park 9, .summary 9 7 (.SessionChanged (row "new"))] := by
  obtain ⟨out, after, run, issued, all⟩ := label empty 9#u64 waiting () (some (row "new")) true
    (by simp [waiting, count, event, queuedSummary, List.countP_cons]; scalar_tac)
  refine ⟨out, _, run, ?_, by simp, ?_⟩
  · simpa [waiting, count, event, queuedSummary, List.countP_cons] using issued
  · simpa [waiting, empty, log, number, last, count, event, queuedSummary, List.countP_cons] using all

theorem exited :
    ∃ d after out, waiting.drain 9#u64 (some (.SessionExited ended)) = ok (d, after) ∧
      d.publish empty = ok out ∧ d.change = ok none ∧ after.issued.val = 7 ∧
      log out = [.raw (.Bell "t"), .summary 9 6 (.SessionChanged (row "old")),
        .raw (.CommandStarted "t" 3#u64), .summary 9 7 (.SessionExited ended)] := by
  have reserved := capture waiting 9#u64 (some (.SessionExited ended))
  simp only at reserved
  rw [ite_eq_left (by simp [waiting, count, event, queuedSummary, List.countP_cons]; scalar_tac)] at reserved
  obtain ⟨after, run, value⟩ := reserved
  obtain ⟨out, sent, all⟩ := publish ⟨9#u64, waiting.events, waiting.issued, some (.SessionExited ended)⟩ empty
    (by simp [waiting, count, event, queuedSummary, List.countP_cons]; scalar_tac)
  refine ⟨_, _, out, run, sent, by rw [change], ?_, ?_⟩
  · simpa [waiting, count, event, queuedSummary, List.countP_cons] using value
  · simpa [waiting, empty, log, number, last, count, event, queuedSummary, List.countP_cons] using all

theorem quiet : ∃ out, (⟨.new _, 5#u64⟩ : Session).drain 9#u64 none =
      ok (⟨9#u64, .new _, 5#u64, none⟩, ⟨.new _, 5#u64⟩) ∧
    (⟨9#u64, .new _, 5#u64, none⟩ : Drain).publish empty = ok out ∧ log out = [] := by
  have reserved := capture ⟨.new _, 5#u64⟩ 9#u64 none
  simp only at reserved
  rw [ite_eq_left (by simp [count]; scalar_tac)] at reserved
  obtain ⟨after, run, value⟩ := reserved
  have : after = 5#u64 := UScalar.eq_of_val_eq (by simpa [count] using value)
  subst after
  obtain ⟨out, sent, all⟩ := publish ⟨9#u64, .new _, 5#u64, none⟩ empty (by simp [count]; scalar_tac)
  exact ⟨out, run, sent, by simpa [empty, log, number, last] using all⟩

theorem exhausted : ∃ e, (⟨.new _, 18446744073709551615#u64⟩ : Session).drain 9#u64
    (some (.SessionExited ended)) = fail e := by
  have reserved := capture ⟨.new _, 18446744073709551615#u64⟩ 9#u64 (some (.SessionExited ended))
  simp only at reserved
  rwa [ite_eq_right (by simp [count]; scalar_tac)] at reserved

end Example

end SummaryDrain

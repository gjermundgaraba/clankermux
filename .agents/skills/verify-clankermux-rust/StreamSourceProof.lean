import Life
import Resize
import OutputLog
import V2.StreamSource

open Aeneas Aeneas.Std Result entry.stream entry.source
open entry.proto.message (Exit)
open StreamProof V2.StreamSource

namespace StreamSourceProof

abbrev Ended := Option (String × Exit)

def session (s : entry.stream.Stream) (done : Ended) : Session :=
  ⟨done.map Prod.fst, done.map Prod.snd, .Live ⟨s⟩⟩

def state (xs : List Std.U8) (ms : List Recorded) (done : Ended) : State :=
  ⟨history xs ms, done.map (fun p => exit p.2)⟩

theorem create (limits : entry.proto.limits.Limits) :
    ∃ c l s, entry.source.create limits = ok (session s none) ∧
      c.val = min limits.ring.val Std.Usize.max ∧ l.val = min limits.markers.val Std.Usize.max ∧
      Reachable c l [] [] s ∧ state [] [] none = start := by
  obtain ⟨c, ring, rc⟩ := markerCap limits.ring
  obtain ⟨l, markers, ml⟩ := markerCap limits.markers
  obtain ⟨s, init⟩ := constructSuccess c l
  refine ⟨c, l, s, ?_, rc, ml, .start init, rfl⟩
  simp only [entry.source.create, ring, markers, init, bind_ok]
  rfl

theorem output (s : entry.stream.Stream) (done : Ended) (chunk : Slice Std.U8) :
    (session s done).output chunk = (do
      let next ← s.append chunk
      ok (session next done)) := by
  rfl

theorem legal {xs ms done} (v : Valid (state xs ms done)) :
    Finality.Legal xs ms ∧ (done = none → Finality.Running ms) := by
  have final (m : Recorded) (mem : m ∈ ms) (e : Exit) (eq : m.kind = .Exited e) :=
    v.final (marker m) (List.mem_map_of_mem mem) (exit e) (by simp [marker, eq, kind])
  constructor
  · intro m mem e eq
    obtain ⟨seq, offset, _⟩ := final m mem e eq
    simpa only [state, history, marker, List.length_map] using And.intro offset seq
  · rintro rfl m mem e eq
    exact nomatch (final m mem e eq).2.2

theorem resized {s : entry.resize.Session} {l after : entry.resize.Live}
    (live : s.body = .Live l) (d : entry.proto.message.Size) {u}
    (call : s.resize_to d.cols d.rows d.cell_width d.cell_height = ok (true, u))
    (result : u.body = .Live after) :
    l.stream.add_marker (.Resized d.cols d.rows) = ok after.stream := by
  rw [Resize.resizeTo _ _ live] at call
  split at call
  · simp at call
  split at call
  · simp at call
  cases put : l.stream.add_marker (.Resized d.cols d.rows) <;> simp [put] at call
  cases h : s.revision + 1#u64 <;> simp [h] at call
  subst u
  cases result
  rfl

inductive Writes (origin : Stream) : List Action → Ended → Stream → Prop where
  | first : Writes origin [] none origin
  | output {actions s chunk t} : Writes origin actions none s →
      (session s none).output chunk = ok (session t none) →
      Writes origin (actions ++ [.output (chunk.val.map byte)]) none t
  | resized {actions done} {s : entry.resize.Session} {l after : entry.resize.Live} {u}
      (d : entry.proto.message.Size) :
      Writes origin actions done l.stream →
      (∃ live, (Life.session l.stream done).running = ok (.Ok live)) →
      s.body = .Live l →
      s.resize_to d.cols d.rows d.cell_width d.cell_height = ok (true, u) →
      u.body = .Live after →
      Writes origin (actions ++ [.resized d.cols.val d.rows.val]) done after.stream
  | ended {actions s e stamp t} : Writes origin actions none s →
      Life.finish s e stamp = ok (t, stamp, e) →
      Writes origin (actions ++ [.exited (exit e)]) (some (stamp, e)) t

theorem collect {s c l xs ms} (r : Reachable c l xs ms s) (chunks : List (List UInt8))
    (room : xs.length + chunks.flatten.length ≤ min Std.U64.max Std.Usize.max) :
    ∃ t ys, Writes s (chunks.map Action.output) none t ∧ Reachable c l ys ms t ∧
      ys.length = xs.length + chunks.flatten.length := by
  induction chunks using List.reverseRecOn with
  | nil => exact ⟨s, xs, .first, r, rfl⟩
  | append_singleton chunks bs ih =>
    simp only [List.flatten_append, List.flatten_singleton, List.length_append] at room
    obtain ⟨prior, ys, steps, reach, length⟩ := ih (by omega)
    let input := Slice.from (bs.map (fun u => (⟨u.toBitVec⟩ : Std.U8))) (by simp; omega)
    have size : input.val.length = bs.length := by simp [input]
    have eq : input.val.map byte = bs := by simp [input, byte, Function.comp_def]
    obtain ⟨next, append⟩ := appendSuccess reach input
      (by scalar_tac) (by scalar_tac)
    refine ⟨next, ys ++ input.val, ?_, reach.append append, ?_⟩
    · simp only [List.map_append, List.map_singleton]
      simpa only [eq] using Writes.output (t := next) (chunk := input) steps
        (by rw [output, append, bind_ok])
    · simp [length, size, Nat.add_assoc]

theorem refineWrites {c l s xs ms actions done u}
    (r : Reachable c l xs ms s) (v : Valid (state xs ms none))
    (writes : Writes s actions done u) :
    ∃ ys ns, run (state xs ms none) actions = some (state ys ns done) ∧
      Reachable c l ys ns u ∧ Reconnect.Grows s xs ms u ys ns ∧
      ∀ t, Segment c l s xs ms t u ys ns t [] := by
  induction writes with
  | first => exact ⟨xs, ms, rfl, r, .refl, fun _ => .first⟩
  | @output actions prev chunk t _ call ih =>
    obtain ⟨ys, ns, steps, reach, grew, segments⟩ := ih
    rw [output] at call
    cases put : prev.append chunk <;> simp [put, session] at call
    subst t
    have running := (legal (valid v steps)).2 rfl
    refine ⟨ys ++ chunk.val, ns, ?_, reach.append put, .append grew put,
      fun t => .write (segments t) running put⟩
    rw [run_append, steps]
    simp [run, state, step, history, V2.History.write]
  | @resized actions done session l after u d _ guard live call result ih =>
    obtain ⟨ys, ns, steps, reach, grew, segments⟩ := ih
    cases done with
    | some pair =>
      obtain ⟨live, h⟩ := guard
      obtain ⟨_, no⟩ := (Life.guards l.stream pair.2 pair.1).2.2.2
      exact absurd (ok_injective (no.symm.trans h)) (by simp)
    | none =>
      have put := resized live d call result
      have running := (legal (valid v steps)).2 rfl
      refine ⟨ys, ns ++ [⟨ns.length + 1, ys.length, .Resized d.cols d.rows⟩], ?_,
        reach.add put, .add grew put, fun t => .mark (segments t) running put⟩
      rw [run_append, steps]
      simp [run, state, step, history, marker, kind, V2.History.mark]
  | @ended actions prev e stamp t _ call ih =>
    obtain ⟨ys, ns, steps, reach, grew, segments⟩ := ih
    rw [Life.ended] at call
    cases put : prev.add_marker (.Exited e) <;> simp [put] at call
    subst t
    have running := (legal (valid v steps)).2 rfl
    refine ⟨ys, ns ++ [⟨ns.length + 1, ys.length, .Exited e⟩], ?_, reach.add put, .add grew put,
      fun t => .mark (segments t) running put⟩
    rw [run_append, steps]
    simp [run, state, step, history, marker, kind, V2.History.mark]

theorem sealed {limits s before e a rest done u}
    (init : entry.source.create limits = ok (session s none)) :
    ¬ Writes s (before ++ .exited e :: a :: rest) done u := by
  intro writes
  obtain ⟨_, _, first, created, _, _, r, _⟩ := create limits
  have eq : s = first := by simpa [session] using ok_injective (init.symm.trans created)
  subst first
  obtain ⟨_, _, steps, _⟩ := refineWrites r initial writes
  rw [V2.StreamSource.sealed] at steps
  contradiction

noncomputable def callback (child : drain.env.Child) (dir : Option marker.env.Path) (id : Str) (handle : Std.U64)
    (managed flushed : Bool) (ps : List V2.OutputLog.Poll) :
    Result (drain.env.Trace × drain.env.Joined × drain.env.History) :=
  let input := drain.env.Trace.mk ps flushed false []
  if managed then
    drain.managed (OutputLog.screen (some handle)) input OutputLog.empty child () () ⟨dir, []⟩ id
  else drain.created ⟨(), handle, ()⟩ input OutputLog.empty child (OutputLog.present dir.isSome) ⟨dir, []⟩ id

theorem joined (child : drain.env.Child) (dir : Option marker.env.Path) (id : Str) (handle : Std.U64)
    {managed flushed ps} {read : V2.OutputLog.End} (hasLog : managed = true → dir.isSome)
    (room : read.raw.length ≤ Std.U64.max)
    (reader : V2.OutputLog.scan (some handle.val) managed flushed (V2.OutputLog.start dir.isSome) ps = some read) :
    let e := Follow.toStream (OutputLog.reaped child managed)
    ∃ trace handoff,
      callback child dir id handle managed flushed ps =
        ok (trace, OutputLog.joined (OutputLog.initial (if managed then some handle else none)) (some handle), handoff) ∧
      trace.events = read.effects ∧
      V2.OutputLog.Targets (some handle.val) trace.events ∧
      (handoff.calls.map OutputLog.call).getLast? = some (.ended handle.val (exit e)) := by
  intro e
  have projection : exit e = Follow.status (OutputLog.reaped child managed) :=
    (Follow.sharedExit _).1
  rw [projection]
  cases managed with
  | true =>
    cases dir with
    | none => exact nomatch hasLog rfl
    | some path =>
      obtain ⟨_, t, h, _, _, events, done, calls⟩ :=
        OutputLog.managed path id ps (some handle) flushed child read room reader
      exact ⟨t, h, done, events, by rw [events]; exact V2.OutputLog.targets _ _ _ _ _ _ reader, by rw [calls]; rfl⟩
  | false =>
    obtain ⟨_, t, h, _, _, events, done, calls⟩ :=
      OutputLog.created dir id handle ps flushed child read room reader
    refine ⟨t, h, done, events, by rw [events]; exact V2.OutputLog.targets _ _ _ _ _ _ reader, ?_⟩
    rw [calls]
    cases dir <;> cases bad : read.incomplete <;> simp [V2.OutputLog.created, bad]

theorem drained {limits origin u managed flushed polls} {read : V2.OutputLog.End}
    (actions : List Action) (stamp : String) (child : drain.env.Child)
    (dir : Option marker.env.Path) (id : Str) (handle : Std.U64) (hasLog : managed = true → dir.isSome)
    (init : entry.source.create limits = ok (session origin none))
    (reader : V2.OutputLog.scan (some handle.val) managed flushed (V2.OutputLog.start dir.isSome) polls = some read)
    (room : read.raw.length ≤ Std.U64.max) (stepsFit : actions.length < min Std.Usize.max Std.U64.max)
    (order : actions.filterMap sent = read.effects.filterMap V2.OutputLog.output)
    (writes : Writes origin actions none u) :
    let e := Follow.toStream (OutputLog.reaped child managed)
    ∃ c l xs ms v trace handoff,
      callback child dir id handle managed flushed polls =
        ok (trace, OutputLog.joined (OutputLog.initial (if managed then some handle else none)) (some handle), handoff) ∧
      trace.events = read.effects ∧
      V2.OutputLog.Targets (some handle.val) trace.events ∧
      (handoff.calls.map OutputLog.call).getLast? = some (.ended handle.val (exit e)) ∧
      Reachable c l xs ms u ∧ (history xs ms).bytes = read.raw ∧ Finality.Running ms ∧
      Life.finish u e stamp = ok (v, stamp, e) ∧
      Writes origin (actions ++ [.exited (exit e)]) (some (stamp, e)) v ∧
      let records := ms ++ [⟨ms.length + 1, xs.length, MarkerKind.Exited e⟩]
      run start (actions ++ [.exited (exit e)]) = some (state xs records (some (stamp, e))) ∧
      Reachable c l xs records v ∧ Finality.Legal xs records ∧
      (Life.session v (some (stamp, e))).status = ok .Exited ∧
      ∀ t batches, Finality.Replay c l v xs records t batches →
        ∃ obs, batches.flatten.map (Finality.project t.channel) = obs.map some ∧
        V2.validStream obs ∧ (Finality.Finished xs records t → batches.flatten = []) := by
  intro e
  obtain ⟨trace, handoff, dispatch, events, targets, last⟩ := joined child dir id handle hasLog room reader
  obtain ⟨c, l, initialStream, call, _, _, r, _⟩ := create limits
  have first : origin = initialStream := by
    simpa [session] using ok_injective (init.symm.trans call)
  subst initialStream
  obtain ⟨xs, ms, steps, reach, _⟩ := refineWrites r initial writes
  have live := (legal (valid initial steps)).2 rfl
  have contents : (history xs ms).bytes = read.raw := by
    have body := streamBytes steps
    change (history xs ms).bytes = [] ++ (actions.filterMap sent).flatten at body
    rw [body, order, List.nil_append]
    exact V2.OutputLog.outputRaw (some handle.val) managed dir.isSome flushed polls read reader
  have count : ms.length ≤ actions.length := by
    simpa [state, history] using markerBound steps
  have bound : xs.length ≤ Std.U64.max := by simpa [← contents, history] using room
  obtain ⟨v, put⟩ := markerSuccess reach (.Exited e)
    (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have complete : Life.finish u e stamp = ok (v, stamp, e) := by
    rw [Life.ended, put, bind_ok]
  refine ⟨c, l, xs, ms, v, trace, handoff, dispatch, events, targets, last, reach, contents, live, complete,
    .ended writes complete, ?_⟩
  intro records
  have closed : run start (actions ++ [.exited (exit e)]) =
      some (state xs records (some (stamp, e))) := by
    rw [run_append]
    change run start actions = some (state xs ms none) at steps
    rw [steps]
    simp [run, step, records, state, history, marker, kind, V2.History.mark]
  have okHistory := (legal (valid initial closed)).1
  exact ⟨closed, reach.add put, okHistory, (Life.guards v e stamp).2.2.1,
    fun _ _ chain => Finality.replayFinality (reach.add put) okHistory chain⟩

theorem driven {limits managed flushed polls} {read : V2.OutputLog.End}
    (stamp : String) (child : drain.env.Child) (dir : Option marker.env.Path)
    (id : Str) (handle : Std.U64) (hasLog : managed = true → dir.isSome)
    (reader : V2.OutputLog.scan (some handle.val) managed flushed (V2.OutputLog.start dir.isSome) polls = some read)
    (room : read.raw.length ≤ min Std.Usize.max Std.U64.max)
    (count : (read.effects.filterMap V2.OutputLog.output).length < min Std.Usize.max Std.U64.max) :
    let e := Follow.toStream (OutputLog.reaped child managed)
    ∃ origin u trace handoff v c l xs ms,
      entry.source.create limits = ok (session origin none) ∧
      callback child dir id handle managed flushed polls =
        ok (trace, OutputLog.joined (OutputLog.initial (if managed then some handle else none)) (some handle), handoff) ∧
      V2.OutputLog.Targets (some handle.val) trace.events ∧
      (handoff.calls.map OutputLog.call).getLast? = some (.ended handle.val (exit e)) ∧
      Writes origin ((trace.events.filterMap V2.OutputLog.output).map Action.output) none u ∧
      Life.finish u e stamp = ok (v, stamp, e) ∧
      Reachable c l xs ms v ∧
      history xs ms = ⟨read.raw, [⟨1, read.raw.length, .exited (exit e)⟩]⟩ := by
  intro e
  let chunks := read.effects.filterMap V2.OutputLog.output
  obtain ⟨_, _, origin, init, _, _, reach, _⟩ := create limits
  have bytes : chunks.flatten = read.raw :=
    V2.OutputLog.outputRaw _ _ _ _ _ _ reader
  obtain ⟨u, ys, writes, before, _⟩ := collect reach chunks (by rw [bytes]; simp; omega)
  have order : (chunks.map Action.output).filterMap sent = chunks := by
    induction chunks with
    | nil => rfl
    | cons a rest ih => simp [sent, ih]
  obtain ⟨c, l, xs, ms, v, t, h, actual, events, targets, last, prior, raw, _, fin, _, _, r, _⟩ :=
    drained (chunks.map Action.output) stamp child dir id handle hasLog init reader
      (by omega) (by simpa only [List.length_map] using count) order writes
  refine ⟨_, _, _, _, _, _, _, _, _, init, actual, targets, last, by rw [events]; exact writes, fin, r, ?_⟩
  have empty : ms = [] := List.length_eq_zero_iff.mp
    ((historyMarkers prior).2.1.symm.trans (historyMarkers before).2.1)
  subst ms
  change xs.map byte = read.raw at raw
  have size : xs.length = read.raw.length := by rw [← raw, List.length_map]
  simp [history, marker, kind, raw, size, e]


namespace Example

private def actions : List Action :=
  [.output [255, 0], .resized 90 30, .output [65]]

private def child : drain.env.Child := ⟨.Signal "TERM", none⟩

private def read : V2.OutputLog.End :=
  ⟨[255, 0, 65], [.write [255, 0] false, .output 7 [255, 0], .emit, .output 7 [65], .emit], true⟩

theorem failedLog (limits : entry.proto.limits.Limits) (dir : marker.env.Path) (id : Str) :
    ∃ origin u v trace handoff c l xs ms,
      entry.source.create limits = ok (session origin none) ∧
      callback child (some dir) id 7#u64 true true OutputLog.Example.late =
        ok (trace, OutputLog.joined (OutputLog.initial (some 7#u64)) (some 7#u64), handoff) ∧
      trace.events = read.effects ∧
      (handoff.calls.map OutputLog.call).getLast? = some (.ended 7 (.signal "TERM")) ∧
      Writes origin actions none u ∧
      Life.finish u (.Signal "TERM") "now" = ok (v, "now", .Signal "TERM") ∧
      Reachable c l xs ms v ∧
      history xs ms = ⟨[255, 0, 65], [⟨1, 2, .resized 90 30⟩, ⟨2, 3, .exited (.signal "TERM")⟩]⟩ := by
  obtain ⟨c, l, origin, init, _, _, r, _⟩ := create limits
  let a := Slice.from [255#u8, 0#u8] (by scalar_tac)
  let b := Slice.from [65#u8] (by scalar_tac)
  obtain ⟨s, first⟩ := appendSuccess r a (by simp [a, UScalar.inBounds])
    (by simp only [List.length_nil, Nat.zero_min, Nat.zero_add]; scalar_tac)
  let d : entry.proto.message.Size := ⟨90#u16, 30#u16, none, none⟩
  let live : entry.resize.Live :=
    ⟨⟨⟨80#u16, 24#u16, none, none⟩, 80#u16, 24#u16, false, none⟩, s, none⟩
  let engine : entry.resize.Session := ⟨.Live live, (), 0#u64⟩
  obtain ⟨next, after, view, resize, _, grew⟩ :=
    Resize.marker (s := engine) (l := live) rfl (r.append first)
      (by simp [a, UScalar.inBounds]) (by simp [UScalar.inBounds])
      (by simp only [List.length_nil, Nat.zero_sub]; scalar_tac)
      (by simp [engine, UScalar.inBounds]) d
  obtain ⟨u, last⟩ := appendSuccess grew b (by simp [a, b, UScalar.inBounds])
    (by simp [a, b]; scalar_tac)
  have writes : Writes origin actions none u := by
    have wrote := Writes.output (origin := origin) (chunk := a) (t := s)
      .first (by rw [output, first, bind_ok])
    have sized := Writes.resized (s := engine) (l := live) d wrote
      ⟨_, rfl⟩ rfl resize view
    exact Writes.output (chunk := b) sized (by rw [output, last, bind_ok])
  obtain ⟨c, l, xs, ms, v, trace, h, dispatch, events, _, given, _, _, _, finish, _, steps, reached, _⟩ :=
    drained (managed := true) (flushed := true) (read := read) (polls := OutputLog.Example.late)
      actions "now" child (some dir) id 7#u64 (by simp) init rfl (by simp [read, U64.max_eq])
      (by simp [actions]; scalar_tac) rfl writes
  refine ⟨_, _, _, _, _, _, _, _, _, init, dispatch, events, given, writes, finish, reached, ?_⟩
  exact congrArg State.history (Option.some.inj steps.symm)

end Example
end StreamSourceProof

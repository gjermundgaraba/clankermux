import Epoch

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

theorem parkedMatch {s : Session} {p : Parked} (body : s.body = .Parked p)
    (kept : s.removed = false)
    {w : Waiter} {pass : Observation} {next : plain.Search} {i j : Std.Usize}
    (done : (search w).scan pass.output = ok (some (i,j), next))
    {raw} (valid : Writer next.plain raw next.scanned)
    (ordered : i.val ≤ j.val) (fits : j.val ≤ next.plain.bytes.val.length) :
    let window := view (positions next) raw
    let endpoint := V2.Wait.locate window i.val j.val
    ∃ offset text, w.resolve s pass =
        ok (.Ok (.Fired ⟨.Matched, ⟨p.offset,p.marker⟩, none, some ⟨text, offset⟩, none⟩), update w next) ∧
      offset.val = endpoint.1 ∧
      text = V2.lossy ((window.bytes.drop i.val).take (j.val - i.val)) ∧
      ∀ observation, (V2.Wait.resolve observation window (some (i.val,j.val)) false (fun _ => p.marker.val) =
        .fired (.matched text offset.val) ⟨p.offset.val,p.marker.val⟩ ↔ endpoint.2 = p.offset.val) := by
  obtain ⟨offset, stop, locateCall, coords⟩ := locate (w := positions next) valid i j ordered
    (by simpa only [view, positions, List.length_map] using fits)
  obtain ⟨text, convert, eq⟩ := textSlice next.plain.bytes i j ordered fits
  refine ⟨offset, text, ?_, congrArg Prod.fst coords, eq, ?_⟩
  · simp only [hit kept done, locateCall, bind_ok, convert]
    simp [parkedPosition body]
  · intro observation
    simp only [V2.Wait.wins, V2.Wait.matchAt, ← coords, eq, V2.Wait.Check.fired.injEq,
      V2.Cursor.mk.injEq]
    simp [view, positions]

def Poll (w : Waiter) (v : V2.Wait.Arm) (s after : Session) (now : Nat)
    (timeout : Option Std.U64) (sample : V2.Wait.Sample) (source : Source) : Prop :=
  ∃ pass answer,
    w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass ∧
    w.resolve after pass = ok (answer, w) ∧
    ∀ matcher marker stop notified,
      let result := V2.Wait.turn matcher v (timeout.map UScalar.val) (view ⟨w.scanned,w.plain⟩ [])
        ⟨sample, source, after.removed, marker, stop, notified⟩
      result.1 = view ⟨w.scanned,w.plain⟩ [] ∧ outcome s.wake now answer = some result.2

private theorem poll {w : Waiter} {v : V2.Wait.Arm} {compile now s pos live timeout marker source}
    (armed : armedLike compile now w v) (disabled : v.facts.output = none)
    (observed : Observed w v s pos live now timeout [] marker source) (after : Session) :
    Poll w v s after now timeout (sample s pos live now (prompts live marker)) source := by
  obtain ⟨pass, read, _, fallback⟩ := observed
  have no : (search w).facts.output = none := by
    have same := outputSome armed.1
    rw [disabled] at same
    simpa [search] using same
  have scan := (noOutput (search w) ⟨.Parked ⟨⟩⟩ no pass.output).2
  cases gone : after.removed with
  | true =>
    obtain ⟨msg, call⟩ := removed gone scan
    refine ⟨pass, _, read, call, ?_⟩
    simp [V2.Wait.turn, V2.Wait.scan, disabled, V2.Wait.resolve, gone, outcome]
  | false =>
    refine ⟨pass, _, read, miss gone scan, ?_⟩
    simp [V2.Wait.turn, V2.Wait.scan, disabled, V2.Wait.resolve, gone, fallback]

theorem livePoll {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    (disabled : v.facts.output = none)
    {s : Session} (key : Keyed s.records) {l : Live} (body : s.body = .Live l)
    {c count xs ms} (r : Reachable c count xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (timeout : Option Std.U64) (after : Session) :
    ∃ pos, cursor pos = (history xs ms).cursor ∧
      Poll w v s after now timeout (sample s pos (some l) now
        (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val count.val))) (some (history xs ms,c.val)) := by
  obtain ⟨pos, eq, observed⟩ := liveObserve armed nonnegative key body r fits timeout []
  exact ⟨pos, eq, poll armed disabled observed after⟩

theorem parkedPoll {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    (disabled : v.facts.output = none)
    {s : Session} (key : Keyed s.records) {p : Parked} (body : s.body = .Parked p)
    (timeout : Option Std.U64) (after : Session) :
    Poll w v s after now timeout (sample s ⟨p.offset,p.marker⟩ none now []) none :=
  poll armed disabled (parkedObserve armed nonnegative key body timeout []) after

end Wait

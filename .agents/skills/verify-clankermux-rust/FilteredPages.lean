import TailLoop
import RecordText

open Aeneas Aeneas.Std Result

private theorem filterRoom (frame : Std.U64) : V2.cap frame.val Std.Usize.max - 4096 + 9 ≤ Std.Usize.max := by
  unfold V2.cap
  scalar_tac

namespace Tail

open entry V2.Tail

def Executed (s : stream.Stream) (cut : Nat) (p : text_filter.proto.message.TailParams)
    (frame : Std.U64) (ended : Bool) (expected : Except V2.ErrorCode Page) : Prop :=
    let ring := withSplit s cut
    let start := core.cmp.impls.OrdU64.max p.after s.start
    ∃ limit budget cap stop first second prev init ran out,
      text_filter.limit p frame = ok (.Ok (limit, budget)) ∧
      entry.proto.limits.cap limit = ok cap ∧
      ring.retained_start = ok s.start ∧ ring.offset = ok stop ∧
      ring.read_slices start stop = ok (some (first, second)) ∧ ring.byte_before start = ok prev ∧
      entry.read.Filter.new prev (start.val > p.after.val) = ok init ∧
      let input := first.val ++ second.val
      TailCaller.drive cap budget ended input.length first.val.length input
        (TailCaller.cast init) (0#usize, (0#usize, 0#usize), none) = ok (ran, out) ∧
      TailCaller.View (text_filter.live p stop s.start out ran) expected

theorem liveRun {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (p : text_filter.proto.message.TailParams)
    (valid : p.after.val ≤ xs.length) (frame : Std.U64) (ended : Bool)
    (positive : 0 < (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes)
    (width : (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes ≤ Std.Usize.max) :
    Executed s cut p frame ended
      (page p.after.val (p.max_bytes.map UScalar.val) (V2.cap frame.val Std.Usize.max - 4096)
        (.inr (StreamProof.history xs ms, c.val, ended))) := by
  have request := TailCaller.requested p frame
  dsimp only at request
  rw [ite_eq_right (Nat.ne_of_gt positive)] at request
  obtain ⟨limit, budget, requested, chosen, paid⟩ := request
  obtain ⟨maxBytes, cap, raw⟩ := markerCap limit
  rw [chosen, min_eq_left width] at raw
  obtain ⟨stop, a, b, prev, retained, total, size, read, before, input, view⟩ :=
    chunks r fits cut p.after valid maxBytes.val budget.val ended
  let start := core.cmp.impls.OrdU64.max p.after s.start
  have st : start.val = max p.after.val s.start.val := by simp [start]
  have first := (byteCursors r).2.1
  have capacity : c.val ≤ Std.Usize.max := by scalar_tac
  have count : (a.val ++ b.val).length ≤ Std.Usize.max := by rw [input, List.length_drop]; simp [start] at *; omega
  obtain ⟨init, begin, ran, out, driver, observed⟩ :=
    TailCaller.run prev (start.val > p.after.val) (a.val ++ b.val) maxBytes budget ended
      (paid.symm ▸ filterRoom frame) count a.val.length
  have bound := (bounds (prev.map Wait.byte) (start.val > p.after.val)
    ((a.val ++ b.val).map Wait.byte) maxBytes.val budget.val ended).2.1
  rw [←observed, List.length_map, input, List.length_drop] at bound
  have room : UScalar.inBounds .U64 (max p.after.val s.start.val + ran.consumed.val) := by
    change ran.consumed.val ≤ _ at bound
    unfold UScalar.inBounds at fits ⊢
    simp [start] at *; omega
  rw [List.map_append, V2.Tail.split] at observed
  unfold scan at view
  rw [sameByte, ← observed] at view
  refine ⟨limit, budget, maxBytes, stop, a, b, prev, init, ran, out, requested, cap, retained, total, read, before, begin, driver, ?_⟩
  have result := TailCaller.livePage p stop s.start out ran room
  dsimp only [page]
  rw [ite_eq_right (Nat.ne_of_gt positive), ← raw, ← paid, view]
  rw [ite_eq_right (by omega)] at result
  simpa only [←st] using result

end Tail

namespace Record
open logcheck logcheck.proto.message

def Executed (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (input : V2.Log.FilterInput) (filtered : V2.Tail.Ran)
    (expected : Except V2.ErrorCode V2.Recorded) : Prop :=
    ∃ (count : Std.Usize), ∃ r init ran out,
      count.val = input.bytes.length ∧
      read.record (Follow.registry p.session m path frame) p ⟨count⟩ = ok (.Ok r) ∧
      let i := r.tail.text
      filterInput i = input ∧
      entry.read.Filter.new i.previous i.cut = ok init ∧
      TailCaller.drive i.max i.budget i.complete i.data.val.length i.data.val.length i.data.val
        (TailCaller.cast init) (0#usize, (0#usize, 0#usize), none) = ok (ran, out) ∧
      filtered = ⟨out.out, ran.consumed.val, ran.unfinished⟩ ∧
      Rendered (read.record (Follow.registry p.session m path frame) p ⟨ran.consumed⟩) expected

theorem recordRun (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (bound : p.session.toByteArray.size ≤ Std.U32.max)
    {e w} (window : V2.Log.record (Follow.marker m) (Follow.file path)
      p.after.val (p.max_bytes.map UScalar.val) = .ok (e, w)) :
    Executed m path frame p (w.input (charge frame)) (V2.Recorded.filter (w.input (charge frame)))
      (V2.Recorded.record (Follow.marker m) (Follow.file path) p.after.val
        (p.max_bytes.map UScalar.val) (charge frame)) := by
  have width := V2.Recorded.selectedLength window
  have fits : UScalar.inBounds .Usize w.bytes.length := by unfold V2.tailMaxBytes at width; scalar_tac
  let count := UScalar.ofNatCore (ty := .Usize) _ fits
  have size : count.val = w.bytes.length := UScalar.ofNatCore_val_eq fits
  have checked := selection m path frame p bound ⟨count⟩
  rw [window, (V2.Log.fullWindow e w count.val).mpr size] at checked
  obtain ⟨r, call, selected⟩ := checked
  let i := r.tail.text
  have projected : filterInput i = w.input (charge frame) := (selectedText selected).1
  have budget : i.budget.val = charge frame := congrArg V2.Log.FilterInput.budget projected
  have length : i.data.val.length = w.bytes.length := by
    simpa [filterInput, V2.Log.Window.input] using congrArg (fun j => j.bytes.length) projected
  obtain ⟨init, created, ran, out, driver, observed⟩ := TailCaller.run i.previous i.cut i.data.val i.max
    i.budget i.complete (budget.symm ▸ filterRoom frame) (by rw [length]; scalar_tac) i.data.val.length
  have model : V2.Recorded.filter (w.input (charge frame)) = ⟨out.out, ran.consumed.val, ran.unfinished⟩ := by
    rw [←projected]
    simpa [filterInput, V2.Recorded.filter, sameByte] using observed.symm
  refine ⟨count, r, init, ran, out, size, call, projected, created, driver, model,
    recordText m path frame p bound ⟨ran.consumed⟩ ?_⟩
  intro _ _ selected
  rw [window] at selected
  cases selected
  rw [model]

end Record

import EpochExample

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor)

namespace Wait.Example

def looking (emptyRegex : regex.regex.bytes.Regex) : Facts := ⟨true, some (.Regex emptyRegex), none, false, none⟩

theorem parkedZero (emptyRegex : regex.regex.bytes.Regex) (emptyHit : emptyRegex [] 0 = some (0#usize,0#usize)) :
    ∃ w o next, Waiter.new (looking emptyRegex) ⟨0#u64,0#u64⟩ = ok w ∧
      w.observe parked (some 0) = ok o ∧
      w.resolve parked o = ok (.Ok (.Fired ⟨.Matched,pos,none,some ⟨"",0#u64⟩,none⟩), next) ∧
      (cursor pos).offset ≠ (V2.Wait.locate (V2.Wait.initial 0) 0 0).2 := by
  obtain ⟨w, init, facts, _, _, _, scanned, _, writer, empty⟩ :=
    initWait (looking emptyRegex) ⟨0#u64,0#u64⟩
  have key : Keyed parked.records := by simp [Keyed, ProgramProof.Keyed, asTable, parked]
  have current : parked.cursor = ok pos := by simp [plain.decision.Session.cursor, parked, pos]
  have live : parked.live = ok none := by simp [plain.decision.Session.live, parked]
  let o : Observation := ⟨none, .Ok (.Fired ⟨.Exited,pos,none,none,none⟩)⟩
  have got : w.observe parked (some 0) = ok o := by
    rw [Waiter.observe, fallback _ _ key pos none _ current live]
    simp [o, nextPrompt, fallbackRest, firstRecord, reason, facts, looking, Waiter.unscanned,
      entry.core.option.Option.as_ref, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, live]
    rfl
  let initial : plain.Waiter := ⟨w.scanned,w.plain⟩
  obtain ⟨found,q,raw,step,index,valid,viewEq⟩ :=
    regexStep emptyRegex (w := initial) writer w.scanned (alloc.vec.Vec.new Std.U8)
      (by simp [initial, alloc.vec.Vec.new, writer.size]) w.scanned (by rfl)
  change view initial [] = V2.Wait.initial 0 at empty
  rw [empty, scanned] at index
  change _ = (emptyRegex [] 0).map endpoints at index
  rw [emptyHit] at index
  have indices : found = some (0#usize,0#usize) := by
    cases found with
    | none => contradiction
    | some pair =>
      obtain ⟨a,b⟩ := pair
      change some (a.val,b.val) = some (0,0) at index
      simp at index
      rw [show a = 0#usize from UScalar.eq_of_val_eq index.1, show b = 0#usize from UScalar.eq_of_val_eq index.2]
  subst found
  have scanFound : (search w).scan o.output = ok (some (0#usize,0#usize), armed q (.Regex emptyRegex)) := by
    have h : search w = armed initial (.Regex emptyRegex) := by simp [search, facts, initial, armed, looking]
    rw [h, (noLive initial (.Regex emptyRegex) ⟨⟩).2]
    exact step
  have viewAfter : view q raw = V2.Wait.initial 0 := by
    rw [viewEq,empty,scanned]
    rfl
  obtain ⟨a,z,offsets,coords⟩ := locate (w := q) valid 0#usize 0#usize (by simp) (by simp)
  obtain ⟨text,sliced,textEq⟩ := textSlice q.plain.bytes 0#usize 0#usize (by simp) (by simp)
  rw [viewAfter] at coords
  have start : a = 0#u64 := UScalar.eq_of_val_eq (congrArg Prod.fst coords)
  have blank : text = "" := by simp [textEq]; decide +kernel
  refine ⟨w, o, update w (armed q (.Regex emptyRegex)), init, got, ?_, by decide +kernel⟩
  rw [hit (show parked.removed = false from rfl) scanFound]
  simp only [positions, armed, offsets, sliced, bind_ok, start, blank, Aeneas.Std.uncurry]
  rw [parkedPosition (show parked.body = .Parked ⟨23#u64,1#u64⟩ from rfl)]
  simp [pos]

end Wait.Example

import Observe
import V2.WaitTrace
import V2.Report

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

def moveClock (elapsed : Nat) (t : Int) := t - elapsed

def moveLive (elapsed : Nat) (l : Live) : Live :=
  {l with last_output := moveClock elapsed l.last_output}

def moveSession (elapsed : Nat) (s : Session) : Session :=
  {s with body := match s.body with
    | .Live l => .Live (moveLive elapsed l)
    | .Parked p => .Parked p}

theorem preserved (w : Waiter) (elapsed : Nat) (l : Live) (delay : Option Nat) :
    afterNs (shiftOrigin w elapsed).started delay =
      (afterNs w.started delay).map (moveClock elapsed) ∧
    afterNs (max (shiftOrigin w elapsed).started (moveLive elapsed l).last_output) w.facts.quiet =
      (afterNs (max w.started l.last_output) w.facts.quiet).map (moveClock elapsed) := by
  cases delay <;> cases h : w.facts.quiet <;>
    simp [moveLive, moveClock, shiftOrigin, afterNs] <;> omega

theorem sameClock {compile now w v} (h : armedLike compile now w v) (elapsed : Nat) :
    armedLike compile (now + elapsed) (shiftOrigin w elapsed) v :=
  ⟨h.1, h.2.1, h.2.2.1, (shift now elapsed w).trans h.2.2.2⟩

theorem sameSample (s : Session) (pos : StreamCursor) (l : Live)
    (now elapsed : Nat) (ps : List V2.Cursor) :
    sample (moveSession elapsed s) pos (some (moveLive elapsed l)) (now + elapsed) ps =
      {(sample s pos (some l) now ps) with nowNs := now + elapsed} := by
  simp [sample, moveSession, moveLive, moveClock, instant]

theorem orderedReports (s : Records) :
    reports s = (ProgramProof.table (asTable s)).rows.map fun row =>
      {row with record := V2.Program.resolve (ProgramProof.table (asTable s)).rows row.record} := by
  simp only [reports, ProgramProof.table, asTable, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨id, r, tick⟩
  simp [ProgramProof.row, recordProjection, V2.Program.resolve, app, Pages.record, ProgramProof.table,
    asTable, List.map_map, Function.comp_def]

def InRange (now ceiling : Nat) (instant : Int) := 0 ≤ (now : Int) + instant ∧
    (now : Int) + instant ≤ ceiling

theorem admissible {compile now w v} (armed : armedLike compile now w v)
    {s : Session} {pos prompts t ceiling} {l : Live}
    (started : 0 ≤ (now : Int) + w.started)
    (last : 0 ≤ (now : Int) + l.last_output)
    (fits : V2.Wait.Fits ceiling v (sample s pos (some l) now prompts) t) :
    (∀ d ∈ afterNs w.started (t.map (1000000 * ·)), InRange now ceiling d) ∧
    (∀ q ∈ afterNs (max w.started l.last_output) w.facts.quiet, InRange now ceiling q) := by
  rcases fits with ⟨_, _, _, deadline, quiet⟩
  rw [← armed.2.2.2] at deadline quiet
  have rep := armed.1
  obtain ⟨_,_,delay,_,_⟩ := rep
  simp only [sample, Option.map_some, Option.getD_some] at quiet
  constructor
  · intro d h
    have member := Option.mem_map_of_mem (instant now) h
    rw [lifting now w.started t started] at member
    have bound := deadline _ member
    cases t <;> simp [afterNs] at h
    unfold InRange
    unfold instant at bound
    omega
  · intro q h
    rw [delay] at h
    have member := Option.mem_map_of_mem (instant now) h
    rw [lifting now _ _ (by omega), liftingMax] at member
    have bound := quiet _ member
    cases hh : v.facts.quietMs <;> simp [hh, afterNs] at h
    unfold InRange
    unfold instant at bound
    omega

end Wait

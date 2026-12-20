import V2.Attention
import V2.Report

namespace V2.Program

inductive AfterExit (before : Table) : Table → Prop where
  | cleanup : AfterExit before (dropTransient before).2
  | edit {t : Table} (prior : AfterExit before t) (ids : Option (List String)) :
      AfterExit before {t with rows := (ack ids t.rows).2}

def withoutSeen (r : Reported) : Reported :=
  {r with record := {r.record with seen := none}}

private theorem marksOnly (ids : Option (List String)) (rows : List Reported) :
    (rows.map (update ids)).map withoutSeen = rows.map withoutSeen := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, update]
  split <;> rfl

theorem AfterExit.stable {before t : Table} (legal : AfterExit before t) :
    let kept := (dropTransient before).2.rows
    t.tick = before.tick ∧ t.rows.map withoutSeen = kept.map withoutSeen ∧
      (resolvedReports t.rows).map withoutSeen = (resolvedReports kept).map withoutSeen := by
  induction legal with
  | cleanup => exact ⟨rfl, rfl, rfl⟩
  | edit prior ids ih =>
    refine ⟨ih.1, (marksOnly ids _).trans ih.2.1, ?_⟩
    rw [resolvedAck, marksOnly]
    exact ih.2.2

theorem AfterExit.noReport {before t : Table} (legal : AfterExit before t)
    (limit : Nat) (p : Report) (now : String) (state : ProgramState) (set : p.state = some state) :
    ¬ AfterExit before (applyReport t limit p now).2 := by
  intro later
  have tick : (applyReport t limit p now).2.tick = t.tick + 1 := by
    simp only [applyReport, set, publish, evict]
    split
    · split <;> rfl
    · rfl
  exact Nat.succ_ne_self t.tick (tick.symm.trans (later.stable.1.trans legal.stable.1.symm))

end V2.Program

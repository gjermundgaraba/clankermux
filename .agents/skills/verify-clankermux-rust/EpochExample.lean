import Epoch

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision

namespace Wait.Example

def parked : Session :=
  ⟨"parked", some "ended", none, 1, ⟨[],0#u64⟩, false, .Parked ⟨23#u64,1#u64⟩⟩

def statusFacts : Facts :=
  ⟨false, none, some (⟨Slice.from [ProgramState.Idle] (by scalar_tac)⟩, none), false, none⟩

def pos : StreamCursor := ⟨23#u64,1#u64⟩

def oneMs (w : Waiter) := afterNs w.started (some 1000000)

theorem clockControl :
    ∃ w, Waiter.new statusFacts pos = ok w ∧
      (shiftOrigin w 1000000).fallback parked (oneMs (shiftOrigin w 1000000)) =
        ok (.Ok (.Fired ⟨.Timeout,pos,none,none,none⟩)) ∧
      w.fallback parked (oneMs w) = ok (.Ok (.Pending 1 (some 1000000))) := by
  obtain ⟨w, call, start⟩ := initWait statusFacts pos
  have first := start.1
  have clock := start.2.2.2.1
  have key : Keyed parked.records := by simp [Keyed, ProgramProof.Keyed, asTable, parked]
  have current : parked.cursor = ok pos := by simp [plain.decision.Session.cursor, parked, pos]
  have live : parked.live = ok none := by simp [plain.decision.Session.live, parked]
  refine ⟨w, call, ?_, ?_⟩
  all_goals
    rw [fallback _ _ key pos none _ current live]
    simp [nextPrompt, fallbackRest, firstRecord, reason, timer, earlier, parked, shiftOrigin,
      first, statusFacts, oneMs, afterNs, clock]

end Wait.Example

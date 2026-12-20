import V2.SaveCapture
import V2.Shutdown
import V2.Withdrawal

namespace V2.Withdrawal

open Lifecycle

def retired (s : SaveCut.State) : SaveCut.State :=
  let (current, slot) := retire s.slot
  let removed := if current = some s.key.handle then true else s.terminal.removed
  {s with slot, terminal := {s.terminal with removed}}

theorem hidden (s : SaveCut.State) (same : SaveCut.visible s) :
    ¬ SaveCut.visible (retired s) ∧ (retired s).terminal.gone ∧
    (retired s).key = s.key ∧ Shutdown.finalSave (retired s).terminal = .remove := by
  unfold SaveCut.visible at same
  simp [SaveCut.visible, retired, retire, same, Terminal.gone, Shutdown.finalSave]

theorem other (s : SaveCut.State) (other : ¬ SaveCut.visible s) :
    (retired s).terminal = s.terminal := by
  unfold SaveCut.visible at other
  simp [retired, retire, other]

def Pending (s old : SaveCut.State) (ms : Int) (p : SaveCut.Pair) : Prop :=
  old.key = p.key ∧ old.schedule.started = s.schedule.started ∧
  old.lastGeneration = p.generation ∧ s.lastGeneration < old.lastGeneration ∧
  ∀ error : Option Unit,
    Parking.captured s.lastGeneration ms (.ready p.bytes p.file) error (retired old).terminal.gone =
      ⟨some (p.file, old.lastGeneration, p.bytes), old.lastGeneration, .remove⟩

theorem pendingWrite {encodes screen s view cs engine stamp ms p}
    (pair : SaveCut.Coherent encodes screen s view cs engine stamp ms p)
    (old : SaveCut.State) (visible : SaveCut.visible old)
    (observed : SaveCut.State) (recheck : observed = retired old)
    (key : observed.key = s.key) (start : observed.schedule.started = s.schedule.started)
    (allocated : observed.lastGeneration = Parking.generation ms s.lastGeneration) :
    Pending s old ms p := by
  subst observed
  have counter : old.lastGeneration = p.generation := allocated.trans pair.generation.symm
  have advanced : s.lastGeneration < old.lastGeneration := by
    rw [counter, pair.generation]
    exact Nat.le_max_left _ _
  refine ⟨key.trans pair.identity.symm, start, counter, advanced, ?_⟩
  intro error
  rw [(hidden old visible).2.1, counter, pair.generation]
  rfl

theorem rejectedCapture {B F E : Type} (s : SaveCut.State) (same : SaveCut.visible s)
    (millis : Int) (err : E) :
    let gone := (retired s).terminal.gone
    Parking.captured (Bytes := B) (File := F) s.lastGeneration millis (.failed err) none gone =
      ⟨none, s.lastGeneration, .remove⟩ ∧
    Parking.captured (Bytes := B) (File := F) (Error := E) s.lastGeneration millis .skipped none gone =
      ⟨none, s.lastGeneration, .skip⟩ := by
  simp [Parking.captured, (hidden s same).2.1]

end V2.Withdrawal

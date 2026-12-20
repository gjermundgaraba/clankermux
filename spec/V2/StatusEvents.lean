import V2.Publication
import V2.Report

namespace V2.Publication

open Program

def ValidChanges (changes : List StatusChange) : Prop :=
  ∀ id change, change ∈ changes → (Event.status id change).valid

private theorem removal (ids : List String) (why : StatusReason)
    (notAck : why ≠ .ack) (notReport : why ≠ .report) : ValidChanges (Program.removed ids why) := by
  cases ids <;> simp [ValidChanges, Program.removed, Event.status, Event.valid, notAck, notReport]

theorem reportReasons (t : Table) (max : Nat) (p : Report) (now : String) :
    ValidChanges (applyReport t max p now).1 := by
  unfold applyReport
  cases p.state with
  | none => exact removal _ .clear (by decide) (by decide)
  | some state =>
    intro id change member
    rcases List.mem_cons.mp member with rfl | other
    · exact .inr rfl
    · exact removal _ .evicted (by decide) (by decide) id change other

theorem ackReasons (ids : Option (List String)) (rows : List Reported) :
    ValidChanges (ack ids rows).1 := by
  intro id change member
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp member
  exact .inl rfl

theorem cleanupReasons (t : Table) (why : StatusReason) (call : why = .prompt ∨ why = .exit) :
    ValidChanges (Program.removed (dropTransient t).1 why) := by
  rcases call with rfl | rfl <;> exact removal _ _ (by decide) (by decide)

theorem restoreReasons (rows : List StatusRecord) : ValidChanges (load rows).1 :=
  removal _ .restore (by decide) (by decide)

end V2.Publication

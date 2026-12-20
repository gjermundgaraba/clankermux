import V2.Stream
import V2.SessionState

namespace V2.Activation

def done (status : Status) (latest : Nat) (cursor : Cursor) : Bool :=
  status != .running && cursor.marker == latest

def note (done pending : Bool) := done && !pending

def parkCandidate (status : Status) (remaining : Nat) : Bool :=
  status == .running && remaining == 0

inductive Action where
  | finished
  | send (event : StreamEvent)
  deriving DecidableEq, Repr

def afterPull (done pending : Bool) (events : List StreamEvent) : List Action :=
  (if note done pending then [.finished] else []) ++ events.map .send

theorem deferred (done : Bool) (events : List StreamEvent) :
    afterPull done true events = events.map .send ∧ afterPull done false [] =
      if done then [.finished] else [] := by
  cases done <;> simp [afterPull, note]

theorem atExit (earlier : History) (exit : Exit) {c : Cursor}
    (aligned : (earlier.mark (.exited exit)).Genuine c) (pending : Bool) :
    let h := earlier.mark (.exited exit)
    note (done .exited h.markers.length c) pending = true ↔ c = h.cursor ∧ pending = false := by
  intro h
  have last : ∀ m ∈ h.markers.take c.marker, m.offset ≤ c.offset := aligned.2.2.1
  have hi : c.offset ≤ h.bytes.length := aligned.1
  simp only [note, done, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨_, endMarker⟩, clear⟩
    rw [endMarker, List.take_length] at last
    have lo : h.bytes.length ≤ c.offset :=
      last ⟨earlier.markers.length + 1, _, .exited exit⟩ (by simp [h, History.mark])
    exact ⟨by cases c; congr 1 <;> first | exact Nat.le_antisymm hi lo | exact endMarker, clear⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem residual (earlier : History) (exit : Exit) {start events finish limit budget}
    (served : (earlier.mark (.exited exit)).Serves limit budget start events finish) :
    let h := earlier.mark (.exited exit)
    done .exited h.markers.length finish = true →
      events.flatMap StreamEvent.payload = h.bytes.drop start.offset ∧
      events.flatMap StreamEvent.records = h.markers.drop start.marker := by
  intro h complete
  have endCursor := ((atExit earlier exit served.aligned false).mp (by
    change note (done .exited h.markers.length finish) false = true
    simp [note, complete])).1
  subst finish
  exact served.toDelivers.complete

theorem fabricated :
    let h := StreamExample.ended
    let c : Cursor := ⟨0, 1⟩
    done .exited h.markers.length c = true ∧ c ≠ h.cursor ∧ ¬ h.Genuine c :=
  ⟨rfl, by decide, StreamExample.reconnect.2.2.2.2.1⟩

end V2.Activation

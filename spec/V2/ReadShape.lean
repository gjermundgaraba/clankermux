import V2.Discovery
import V2.PayloadFields
import V2.ReadJson

namespace V2.Payload
open Fields

theorem readShape (r : Read.Reply) (cols : r.cols < 2^16) (rows : r.rows < 2^16)
    (cursor : ∀ p ∈ r.cursor, p.1 < 2^16 ∧ p.2 < 2^16) (off : r.offset < 2^64) :
    result .send .read (readObject r) := by
  simp only [readObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (text _) (by simp)
  apply one (uint cols) (by simp)
  apply one (uint rows) (by simp)
  cases h : r.cursor
  case' none => apply addField none (by rfl)
  case' some p =>
    obtain ⟨x, y⟩ := cursor p h
    refine one ?_ (by simp [cursorObject]) ?_
    · apply obj (by decide)
      apply one (uint x) (by simp)
      exact one (uint y) (by simp) fieldsDone
  all_goals
    apply one (uint off) (by simp)
    apply one (by apply variant; cases r.status <;> decide) (by simp)
    cases r.truncated
    · exact addField none (by rfl) fieldsDone
    · exact one (boolean true) (by simp) fieldsDone

end V2.Payload

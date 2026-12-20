import V2.SessionShape
import V2.TailJson

namespace V2.Payload
open Fields

theorem tailShape (p : Tail.Page) (start : p.startOffset < 2^64) (next : p.nextOffset < 2^64) :
    result .send .tail (tailObject p) := by
  apply obj (by decide)
  apply one (text _) (by simp)
  apply one (uint start) (by simp)
  apply one (uint next) (by simp)
  apply one (boolean _) (by simp)
  cases p.truncated
  · exact addField none (by rfl) fieldsDone
  · exact one (boolean true) (by simp) fieldsDone

theorem recordedShape (e : Exit) (offset : Nat) (p : Tail.Page) (fit : ExitFits e)
    (off : offset < 2^64) (start : p.startOffset < 2^64) (next : p.nextOffset < 2^64) :
    result .send .record (recordedObject e offset p) := by
  apply obj (by decide)
  apply one (exitShape e fit) (by cases e <;> simp [exitObject])
  apply one (uint off) (by simp)
  exact one (tailShape p start next) (by simp [tailObject]) fieldsDone

end V2.Payload

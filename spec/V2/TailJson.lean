import V2.Tail
import V2.SessionJson

namespace V2.Payload

def tailObject (p : Tail.Page) : Json :=
  .obj ([("text", .str p.text), ("start_offset", .int p.startOffset),
    ("next_offset", .int p.nextOffset), ("complete", .bool p.complete)] ++
    if p.truncated then [("truncated", .bool true)] else [])

def recordedObject (e : Exit) (offset : Nat) (p : Tail.Page) : Json :=
  .obj [("exit", exitObject e), ("offset", .int offset), ("tail", tailObject p)]

theorem tailFields (p : Tail.Page) :
    let j := tailObject p
    j.field? "text" = some (.str p.text) ∧ j.field? "start_offset" = some (.int p.startOffset) ∧
    j.field? "next_offset" = some (.int p.nextOffset) ∧ j.field? "complete" = some (.bool p.complete) ∧
    j.field? "truncated" = (if p.truncated then some (.bool true) else none) := by
  rcases p with ⟨_, _, _, _, _ | _⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem recordedFields (e : Exit) (offset : Nat) (p : Tail.Page) :
    let j := recordedObject e offset p
    j.field? "exit" = some (exitObject e) ∧ j.field? "offset" = some (.int offset) ∧
    j.field? "tail" = some (tailObject p) := ⟨rfl, rfl, rfl⟩

theorem pageTruncation {after requested budget source p}
    (page : Tail.page after requested budget source = .ok p) :
    (tailObject p).field? "truncated" =
      if p.startOffset > after then some (.bool true) else none := by
  rw [(tailFields p).2.2.2.2]
  cases source <;>
    simp only [Tail.page, Tail.parked, Tail.live, Tail.reply] at page <;>
    (repeat' split at page) <;> cases page
  all_goals simp

theorem recordedPage (e : Exit) (offset : Nat) {previous bytes start next truncated budget p}
    (page : Tail.record previous bytes start next truncated budget = .ok p) :
    let body := (recordedObject e offset p).field? "tail"
    body.bind (·.field? "complete") = some (.bool true) ∧
    body.bind (·.field? "start_offset") = some (.int start) ∧
    body.bind (·.field? "next_offset") = some (.int next) := by
  rw [(recordedFields e offset p).2.2]
  simp only [Tail.record] at page
  split at page <;> cases page
  cases truncated <;> exact ⟨rfl, rfl, rfl⟩

end V2.Payload

import V2.ReadReply
import V2.SessionJson

namespace V2.Payload

def cursorObject (xy : Nat × Nat) : Json :=
  .obj [("x", .int xy.1), ("y", .int xy.2)]

def readObject (r : Read.Reply) : Json :=
  .obj ([("text", .str r.text), ("cols", .int r.cols), ("rows", .int r.rows)] ++
    optionalField "cursor" cursorObject r.cursor ++
    [("offset", .int r.offset), ("status", .str (statusName r.status))] ++
    if r.truncated then [("truncated", .bool true)] else [])

theorem readFields (r : Read.Reply) :
    let j := readObject r
    j.field? "text" = some (.str r.text) ∧
    j.field? "cols" = some (.int r.cols) ∧ j.field? "rows" = some (.int r.rows) ∧
    j.field? "cursor" = r.cursor.map (fun p => .obj [("x", .int p.1), ("y", .int p.2)]) ∧
    j.field? "offset" = some (.int r.offset) ∧
    j.field? "status" = some (.str (match r.status with
      | .running => "running" | .exited => "exited" | .restored => "restored")) ∧
    j.field? "truncated" = (if r.truncated then some (.bool true) else none) := by
  rcases r with ⟨_, _, _, _ | _, _, s, _ | _⟩ <;> cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end V2.Payload

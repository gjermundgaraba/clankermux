import V2.Pages
import V2.Journal
import V2.Json

namespace V2.Payload

def pageFields (codec : Session → Json) (p : Pages.Page) : List (String × Json) :=
  ("sessions", .arr (p.sessions.map codec)) ::
    p.next.toList.map (fun id => ("next", .str id))

def pageObject (codec : Session → Json) (p : Pages.Page) : Json := .obj (pageFields codec p)

def subscribedObject (codec : Session → Json) (cut : Journal.Cut) (body : Pages.Page ⊕ Bool) : Json :=
  let cursors : List (String × Json) := [("oldest", .int cut.oldest), ("latest", .int cut.latest)]
  match body with
  | .inl page => .obj (pageFields codec page ++ cursors)
  | .inr gap => .obj (cursors ++ [("gap", .bool gap)])

theorem pageSubscription (codec : Session → Json) (cut : Journal.Cut) (p : Pages.Page) :
    let j := subscribedObject codec cut (.inl p)
    j.field? "sessions" = some (.arr (p.sessions.map codec)) ∧
    j.field? "next" = p.next.map Json.str ∧ j.field? "gap" = none ∧
    j.field? "oldest" = some (.int cut.oldest) ∧ j.field? "latest" = some (.int cut.latest) := by
  obtain ⟨_, _ | _⟩ := p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cursorSubscription (codec : Session → Json) (cut : Journal.Cut) (gap : Bool) :
    let j := subscribedObject codec cut (.inr gap)
    j.field? "gap" = some (.bool gap) ∧ j.field? "sessions" = none ∧ j.field? "next" = none ∧
    j.field? "oldest" = some (.int cut.oldest) ∧ j.field? "latest" = some (.int cut.latest) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end V2.Payload

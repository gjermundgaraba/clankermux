import V2.WaitArm
import V2.RetainedReports

namespace V2.Wait

def markSelected (ids : Option (List String)) (r : StatusRecord) : StatusRecord :=
  if Program.target ids r then Program.mark r else r

theorem ackRecord (w : Arm) (ids : Option (List String)) (rows : List Reported) :
    status w (Program.resolvedReports (Program.ack ids rows).2) =
      (status w (Program.resolvedReports rows)).map (markSelected ids) := by
  rw [Program.resolvedAck]
  unfold status
  cases h : w.facts.status with
  | none => rfl
  | some f =>
    let matchesRow := fun r : Reported =>
      w.statusSince < r.tick && f.states.contains r.record.state &&
        f.record.all (· == r.record.id)
    have same : matchesRow ∘ Program.update ids = matchesRow := by
      funext r
      simp only [Function.comp_apply, Program.update]
      split <;> rfl
    change ((Program.resolvedReports rows |>.map (Program.update ids)).find? matchesRow).bind
        (fun r => some r.record) =
      Option.map _ (((Program.resolvedReports rows).find? matchesRow).bind (fun r => some r.record))
    rw [List.find?_map, same]
    cases (Program.resolvedReports rows).find? matchesRow with
    | none => rfl
    | some r =>
      change some (Program.update ids r).record = some (markSelected ids r.record)
      unfold Program.update markSelected
      split <;> rfl

namespace Example

private def finalRows : Program.Table :=
  ⟨3, [⟨{id := "app", state := .done, app := some "fixture", updatedAt := "2026-01-01T00:00:01Z", seen := some false}, 1⟩,
       ⟨{id := "app/sub", state := .error, updatedAt := "2026-01-01T00:00:02Z", seen := some false}, 2⟩,
       ⟨{id := "tmp", state := .working, updatedAt := "2026-01-01T00:00:03Z"}, 3⟩]⟩

theorem afterExit :
    let rows := (Program.dropTransient finalRows).2.rows
    let ids := some ["app/sub"]
    let once := Program.ack ids rows
    let w := arm ⟨false, none, some ⟨[.error], some "app/sub"⟩, false, none⟩ ⟨0, 0⟩ 0
    let child : StatusRecord :=
      {id := "app/sub", state := .error, app := some "fixture",
        updatedAt := "2026-01-01T00:00:02Z", seen := some false}
    rows.map (·.record.id) = ["app", "app/sub"] ∧
      status w (Program.resolvedReports rows) = some child ∧
      once.1 = [.changed {child with app := none, seen := some true} .ack] ∧
      status w (Program.resolvedReports once.2) = some {child with seen := some true} ∧
      Program.ack ids once.2 = ([], once.2) := by
  decide +kernel

end Example

end V2.Wait

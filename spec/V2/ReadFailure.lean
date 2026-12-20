import V2.ReadDriver

namespace V2.Read

def Failure (e : ErrorCode) : Prop :=
  e = .invalidRequest ∨ e = .noSuchSession ∨ e = .scopeUnavailable ∨ e = .internal

private def Checked {α} (m : Except ErrorCode α) := ∀ e, m = .error e → Failure e

private theorem bind {α β} {x : Except ErrorCode α} {f : α → Except ErrorCode β}
    (h : Checked x) (k : ∀ v, Checked (f v)) : Checked (x >>= f) := by
  cases x with
  | error e => intro e' eq; cases eq; exact h _ rfl
  | ok v => exact k v

private theorem observation {α} (o : Option α) : Checked (observe o) := by
  cases o <;> simp [Checked,observe,Failure]

private theorem terminal (t : Terminal) (r : Rows) (f : Format) (budget : Nat) :
    Checked (fromTerminal t r f budget) := by
  apply bind
  · cases r <;> simp [Checked,firstRow,observe,Failure] <;> split <;> grind
  intro start
  cases f
  case text =>
    apply bind
    · unfold plain
      repeat' first | apply observation | (apply bind (observation _); intro) | split
      all_goals simp [Checked,pure,Except.pure]
    · simp [Checked,pure,Except.pure]
  all_goals
    unfold styled
    repeat' first | (apply bind (observation _); intro) | split | dsimp only
    all_goals simp [Checked,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,Bind.bind,Except.bind,Failure]

private theorem renderedOutcome (s : Snapshot) (r : Rows) (f : Format)
    (engine : Last.Engine) (limit room : Nat) :
    Checked (s.render r f engine limit room) := by
  unfold Snapshot.render
  split
  · apply bind
    · simp [Checked, Last.select, Failure]; split <;> grind
    intro pair
    unfold Last.replay
    apply bind
    · exact bind (observation _) fun _ => terminal _ _ _ _
    · simp [Checked,pure,Except.pure]
  · split
    · exact terminal _ _ _ _
    · exact bind (observation _) fun _ => terminal _ _ _ _

theorem failure {req found engine limit room e} (failed : read req found engine limit room = .error e) :
    Failure e := by
  suffices Checked (read req found engine limit room) from this _ failed
  apply bind
  · simp [Checked,select,Failure]; split <;> grind
  intro rows
  cases found with
  | none => intro code eq; cases eq; exact .inr (.inl rfl)
  | some s =>
    apply bind
    · simp only [cacheKey,Bind.bind,Except.bind,pure,Except.pure]
      split
      · simp [Checked]
      · simp [Checked]
      · rename_i stamp _ _ _ _
        cases stamp <;> simp [Checked,observe,Failure,Functor.map,Except.map]
    intro k
    apply bind (renderedOutcome _ _ _ _ _ _)
    simp [Checked,pure,Except.pure]

end V2.Read

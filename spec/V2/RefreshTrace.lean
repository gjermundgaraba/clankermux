import V2.RefreshView

namespace V2.Refresh

inductive Phase where
  | loading (after : Option String)
  | ready

structure Worker where
  cursor : Cursor
  sessions : View
  phase : Phase

def publish (worker : Worker) (event : Change) : Worker :=
  {worker with cursor := advance worker.cursor event, sessions := apply worker.sessions event.mutation}

def shown : Option String → Phase
  | none => .ready
  | some key => .loading (some key)

def load (worker : Worker) (p : Listed) : Worker :=
  {worker with sessions := add worker.sessions p.sessions, phase := shown p.next}

def valid (ids : Catalog) (worker : Worker) : Prop :=
  match worker.phase with
  | .loading after => active ids worker.sessions after
  | .ready => complete ids worker.sessions

inductive Receives : Catalog → Worker → List Step → Catalog → Worker → Prop
  | nil {ids worker} : Receives ids worker [] ids worker
  | change {ids worker c rest last out}
      (tail : Receives (mutate ids c.mutation) (publish worker c) rest last out) :
      Receives ids worker (.event c :: rest) last out
  | page {rows worker after size n budget cut rest last out}
      (ordered : Pages.Ordered rows) (positive : 0 < n)
      (request : worker.phase = .loading after)
      (tail : Receives (catalog rows)
        (load worker (listed after cut (Pages.list size n budget rows after))) rest last out) :
      Receives (catalog rows) worker
        (.list (listed after cut (Pages.list size n budget rows after)) :: rest) last out

def changes (xs : List Step) := xs.filterMap fun x =>
  match x with
  | .event e => some e
  | _ => none

theorem tracks {ids worker steps last out} (ran : Receives ids worker steps last out)
    (initial : valid ids worker) :
    valid last out ∧ out.cursor = (changes steps).foldl advance worker.cursor := by
  induction ran with
  | nil => exact ⟨initial,rfl⟩
  | @change ids worker c _ _ _ _ ih =>
    have held : valid (mutate ids c.mutation) (publish worker c) := by
      cases ph : worker.phase with
      | loading a =>
        simp only [valid, ph, publish] at initial ⊢
        exact publication _ _ _ initial _
      | ready =>
        simp only [valid, ph, publish] at initial ⊢
        exact live _ _ initial _
    exact ih held
  | @page rows worker after size n budget cut _ _ _ ordered positive request _ ih =>
    simp only [valid, request] at initial
    have h := page rows ordered size n budget positive worker.sessions after initial
    apply ih
    unfold valid load listed
    cases p : (Pages.list size n budget rows after).next <;> simp [p, shown] at h ⊢ <;> exact h

theorem ready {ids worker steps last out} (ran : Receives ids worker steps last out)
    (initial : valid ids worker) (finished : out.phase = .ready) :
    (∀ key, out.sessions key ≠ none ↔ last key) ∧ out.cursor.epoch = worker.cursor.epoch ∧
      out.cursor.seq = ((changes steps).getLast?.map Change.seq).getD worker.cursor.seq := by
  obtain ⟨ok, eq⟩ := tracks ran initial
  rw [applied] at eq
  simp only [valid,finished] at ok
  rw [eq]
  exact ⟨ok,rfl,rfl⟩

theorem caughtUp {ids worker steps last out} (ran : Receives ids worker steps last out)
    (order : Ordered worker.cursor.epoch worker.cursor.seq steps) :
    out.cursor = ⟨worker.cursor.epoch, worker.cursor.seq + (steps.filterMap sequence).length⟩ := by
  induction ran with
  | nil => rfl
  | @change ids worker c rest _ _ _ ih =>
    obtain ⟨atCut, tail⟩ := order
    change c.seq = worker.cursor.seq + 1 at atCut
    have next : (publish worker c).cursor.seq = worker.cursor.seq + 1 := atCut
    rw [ih (by rw [next]; exact tail), next]
    simp [sequence, publish, advance, Nat.add_assoc, Nat.add_comm 1]
  | page _ _ _ _ ih => exact ih order.2

def replace (prior : Option Worker) (s : Subscription) : Worker :=
  let reset : Worker := ⟨resume (prior.map Worker.cursor) s, empty, .loading none⟩
  match prior, s.gap with
  | some state, false =>
    match state.phase with
    | .ready => state
    | .loading _ => reset
  | _, _ =>
    match s.sessions with
    | none => reset
    | some sessions => {reset with sessions := add empty sessions, phase := shown s.next}

theorem initialPage (epoch : String) (cut : Journal.Cut) (rows : Pages.Registry)
    (size : Session → Nat) (n budget : Nat) (ordered : Pages.Ordered rows) (positive : 0 < n) :
    let p := Pages.list size n budget rows none
    let worker := replace none (subscription epoch cut (.inl p))
    valid (catalog rows) worker ∧ worker.cursor = ⟨epoch, cut.latest⟩ := by
  intro p worker
  have h := page rows ordered size n budget positive empty none (reset _)
  refine ⟨?_,rfl⟩
  unfold valid worker p replace subscription
  cases step : (Pages.list size n budget rows none).next <;>
    simp [step, shown] at h ⊢ <;> exact h

theorem scanned {epoch start cut rows size n budget steps last out}
    (ordered : Pages.Ordered rows) (positive : 0 < n)
    (trace : Ordered epoch start
      (.subscribe (subscription epoch cut (.inl (Pages.list size n budget rows none))) :: steps))
    (ran : Receives (catalog rows)
      (replace none (subscription epoch cut (.inl (Pages.list size n budget rows none))))
      steps last out)
    (finished : out.phase = .ready) :
    complete last out.sessions ∧
      out.cursor = ⟨epoch, start + (steps.filterMap sequence).length⟩ := by
  have atCut : cut.latest = start := trace.1.2.1
  rw [← atCut] at trace ⊢
  exact ⟨(ready ran (initialPage epoch cut rows size n budget ordered positive).1 finished).1,
    caughtUp ran trace.2⟩

theorem rescan (prior : Worker) (epoch : String) (cut : Journal.Cut) (ids : Catalog) :
    let fresh := replace (some prior) (subscription epoch cut (.inr true))
    fresh.phase = .loading none ∧ fresh.sessions = empty ∧ valid ids fresh ∧
      fresh.cursor = ⟨epoch, cut.latest⟩ :=
  ⟨rfl,rfl,reset _,rfl⟩

theorem interrupted (prior : Worker) (cut : Journal.Cut) (ids : Catalog) (after : Option String)
    (partialView : prior.phase = .loading after) :
    let fresh := replace (some prior) (subscription prior.cursor.epoch cut (.inr false))
    fresh.phase = .loading none ∧ fresh.sessions = empty ∧ valid ids fresh ∧
      fresh.cursor = prior.cursor := by
  simp only [replace, subscription, partialView]
  exact ⟨trivial,trivial,reset _,rfl⟩

theorem resumed (prior : Worker) (cut : Journal.Cut) (done : prior.phase = .ready) :
    replace (some prior) (subscription prior.cursor.epoch cut (.inr false)) = prior := by
  simp [replace, subscription, done]

end V2.Refresh

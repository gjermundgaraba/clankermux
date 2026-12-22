namespace V2.Size

structure Dimensions where
  cols : Nat
  rows : Nat
  deriving DecidableEq, Repr

def valid (d : Dimensions) : Prop :=
  0 < d.cols ∧ d.cols ≤ 65535 ∧ 0 < d.rows ∧ d.rows ≤ 65535

instance (d : Dimensions) : Decidable (valid d) := by unfold valid; infer_instance

inductive Policy where
  | latest | smallest | fixed
  deriving DecidableEq, Repr

def policies : List Policy := [.latest, .smallest, .fixed]

theorem complete (p : Policy) : p ∈ policies ∧ policies.Nodup := by
  cases p <;> decide

inductive Source where
  | viewer (id : Nat)
  | resize
  deriving DecidableEq, Repr

structure Viewer where
  id : Nat
  viewport : Option Dimensions
  deriving DecidableEq, Repr

structure State where
  current : Dimensions
  policy : Policy
  viewers : List Viewer
  owner : Option Nat
  deriving DecidableEq, Repr

def defaultPolicy : Policy := .latest

def start (d : Dimensions) (policy : Policy := defaultPolicy) : State :=
  ⟨d, policy, [], none⟩

def smallest (reports : List Dimensions) : Option Dimensions := do
  let cols ← (reports.map Dimensions.cols).min?
  let rows ← (reports.map Dimensions.rows).min?
  return ⟨cols, rows⟩

theorem smallest_iff (xs : List Dimensions) (d : Dimensions) :
    smallest xs = some d ↔
      d.cols ∈ xs.map Dimensions.cols ∧ d.rows ∈ xs.map Dimensions.rows ∧
      ∀ x ∈ xs, d.cols ≤ x.cols ∧ d.rows ≤ x.rows := by
  rcases d with ⟨c, r⟩
  simp [smallest, Option.bind_eq_some_iff, List.min?_eq_some_iff,
    forall_and, and_assoc, and_left_comm, and_comm]
  grind

theorem noReports (xs : List Dimensions) : smallest xs = none ↔ xs = [] := by
  unfold smallest
  cases hc : (xs.map Dimensions.cols).min? with
  | none => simp [show xs = [] by simpa using List.min?_eq_none_iff.mp hc]
  | some c =>
    cases hr : (xs.map Dimensions.rows).min? with
    | none => simp [show xs = [] by simpa using List.min?_eq_none_iff.mp hr]
    | some r =>
      have h : xs ≠ [] := by intro e; simp [e] at hc
      simp [h]

def State.target (s : State) : Option Dimensions :=
  if s.policy = .smallest then smallest (s.viewers.filterMap Viewer.viewport) else none

def State.select (s : State) (from_ : Source) (d : Dimensions) : State :=
  match from_, s.policy with
  | .resize, _ => { s with current := d, owner := none }
  | .viewer id, .latest =>
    { s with current := d, owner := if id ∈ s.viewers.map Viewer.id then some id else none }
  | .viewer _, _ => { s with current := s.target.getD s.current }

def State.setPolicy (s : State) (policy : Policy) : State :=
  let next := { s with policy, owner := none }
  { next with current := next.target.getD s.current }

def State.close (s : State) (id : Nat) (running : Bool) : State :=
  let rest := { s with viewers := s.viewers.filter fun v => v.id != id
                       owner := if s.owner = some id then none else s.owner }
  if running then { rest with current := rest.target.getD s.current } else rest

def State.record (s : State) (id : Nat) (d : Dimensions) : State :=
  { s with viewers := s.viewers.map fun v =>
    if v.id = id then { v with viewport := some d } else v }

def State.owned (s : State) : Prop :=
  ∀ id, s.owner = some id → s.policy = .latest ∧ id ∈ s.viewers.map Viewer.id

theorem ownerAfterReport (s : State) (from_ : Source) (d : Dimensions) (h : s.owned) :
    (s.select from_ d).owned := by
  intro id he
  cases from_ with
  | resize => simp [State.select] at he
  | viewer k =>
    cases hp : s.policy <;> simp [State.select, hp] at he ⊢
    · exact he.2 ▸ he.1
    · cases hp.symm.trans (h id he).1
    · cases hp.symm.trans (h id he).1

theorem ownerAfterClose (s : State) (id : Nat) (running : Bool) (h : s.owned) :
    (s.close id running).owned := by
  intro k he
  cases running <;> simp [State.close] at he ⊢
  all_goals
    obtain ⟨hne, he⟩ := he
    obtain ⟨hp, v, hv, rfl⟩ := (show s.policy = .latest ∧
      ∃ v ∈ s.viewers, v.id = k by simpa using h k he)
    exact ⟨hp, v, ⟨hv, by intro eq; apply hne; rw [he, eq]⟩, rfl⟩

def changes (before after : Dimensions) : List Dimensions :=
  if before = after then [] else [after]

theorem noResize (a b : Dimensions) : changes a b = [] ↔ a = b := by
  simp [changes]

structure Resize where
  cols : Option Nat
  rows : Option Nat
  policy : Option Policy
  deriving DecidableEq, Repr

def Resize.allowed (r : Resize) : Prop :=
  (r.cols.isSome || r.rows.isSome || r.policy.isSome) ∧
    r.cols ≠ some 0 ∧ r.rows ≠ some 0 ∧
    r.cols.getD 1 ≤ 65535 ∧ r.rows.getD 1 ≤ 65535

instance (r : Resize) : Decidable r.allowed := by unfold Resize.allowed; infer_instance

def Resize.explicit (r : Resize) (current : Dimensions) : Option Dimensions :=
  if r.cols.isSome || r.rows.isSome then
    some ⟨r.cols.getD current.cols, r.rows.getD current.rows⟩
  else none

def Resize.apply (r : Resize) (s : State) : Option (State × List Dimensions) := do
  guard r.allowed
  let t := (r.policy.map s.setPolicy).getD s
  let first := changes s.current t.current
  match r.explicit t.current with
  | some d => return (t.select .resize d, first ++ changes t.current d)
  | none => return (t, first)

inductive Scheme where
  | light | dark
  deriving DecidableEq, Repr

structure Profile where
  fg : Option String
  bg : Option String
  cursor : Option String
  scheme : Option Scheme
  deriving DecidableEq, Repr

structure Report where
  dimensions : Dimensions
  cellWidth : Option Nat
  cellHeight : Option Nat
  profile : Option Profile
  deriving DecidableEq

structure Pending where
  id : Nat
  report : Report
  recorded : Bool
  deriving DecidableEq

def cell (old new : Option Nat) : Option Nat :=
  match new with
  | none => old
  | some 0 => none
  | some n => some n

def merge (older : Option Pending) (next : Pending) : Pending :=
  let previous := older.map Pending.report
  let report := { next.report with
    cellWidth := next.report.cellWidth.or (previous.bind Report.cellWidth)
    cellHeight := next.report.cellHeight.or (previous.bind Report.cellHeight)
    profile := next.report.profile.or (previous.bind Report.profile) }
  { next with report, recorded := next.recorded || older.any Pending.recorded }

theorem coalesce (a : Option Pending) (b c : Pending) :
    merge (some (merge a b)) c = merge a (merge (some b) c) := by
  cases a <;> simp [merge, Option.or_assoc, Bool.or_assoc]

def coalesceMillis : Nat := 25

structure Window where
  state : State
  pending : Option Pending
  armed : Bool
  deriving DecidableEq

def Window.submit (w : Window) (id : Nat) (r : Report) : Window × Bool :=
  let s := w.state.record id r.dimensions
  let next := merge w.pending ⟨id, r, decide (s.viewers ≠ w.state.viewers)⟩
  (⟨s, some next, true⟩, !w.armed)

def Window.apply (w : Window) (from_ : Source) (r : Report) :
    Window × List Dimensions :=
  let s := w.state.select from_ r.dimensions
  (⟨s, none, w.armed⟩, changes w.state.current s.current)

def Window.wake (w : Window) (running : Bool) : Window × List Dimensions :=
  match w.pending, running with
  | some p, true => ({w with armed := false} : Window).apply (.viewer p.id) p.report
  | _, _ => (⟨w.state, none, false⟩, [])

def Window.notify (w : Window) (running resized : Bool) : Bool :=
  w.pending.any fun p => p.recorded ||
    (running && (resized || decide (w.state.owner ≠ (w.wake running).1.state.owner)))

theorem late (s : State) (p : Pending) :
    let queued := Window.mk s (some p) true
    queued.notify false false = p.recorded ∧ queued.wake false = (⟨s, none, false⟩, []) := by
  simp [Window.notify, Window.wake]

theorem reuseTimer (s : State) (id : Nat) (a b c : Report) :
    let idle : Window := ⟨s, none, false⟩
    let (queued, first) := idle.submit id a
    let (immediate, _) := queued.apply .resize b
    let (again, second) := immediate.submit id c
    first = true ∧ immediate.pending = none ∧ second = false ∧
      again.pending.map Pending.report = some c := by
  cases c <;> simp [Window.apply, Window.submit, merge]

theorem oneWake (w : Window) (running again : Bool) :
    (w.wake running).1.wake again = ((w.wake running).1, []) := by
  cases hp : w.pending <;> cases running <;> simp [Window.wake, Window.apply, hp]

theorem afterClose (s : State) (p : Pending) (h : s.policy = .latest) :
    (Window.mk (s.close p.id true) (some p) true |>.wake true).1.state.current = p.report.dimensions ∧
    (Window.mk (s.close p.id true) (some p) true |>.wake true).1.state.owner = none := by
  have hp : (s.close p.id true).policy = .latest := h
  have hm : p.id ∉ (s.close p.id true).viewers.map Viewer.id := by
    simp [State.close]
  change ((s.close p.id true).select (.viewer p.id) p.report.dimensions).current = _ ∧
    ((s.close p.id true).select (.viewer p.id) p.report.dimensions).owner = none
  simp only [State.select, hp, ite_eq_right hm, and_self]

theorem twoMarkers :
    let s := State.mk ⟨80, 24⟩ .fixed [⟨1, some ⟨65, 30⟩⟩] none
    let r := Resize.mk (some 88) none (some .smallest)
    r.apply s = some ({ s with current := ⟨88, 30⟩, policy := .smallest },
      [⟨65, 30⟩, ⟨88, 30⟩]) ∧
    (Resize.mk none none none).apply s = none ∧
    (Resize.mk none (some 0) none).apply s = none := by decide

inductive Intent where
  | follow | claim
  deriving DecidableEq, Repr

inductive Decision where
  | ignore | delay | immediate
  deriving DecidableEq, Repr

def mayFollow (writers : List Nat) (owner pending : Option Nat) (id : Nat) : Bool :=
  (owner == some id || (owner.isNone && writers.all (· == id))) &&
    pending.all (· == id)

def decideReport (policy : Policy) (writers : List Nat) (owner pending : Option Nat)
    (live : Bool) (id : Nat) : Option Intent → Decision
  | none => .delay
  | some intent =>
    if id ∉ writers then .ignore
    else if policy ≠ .latest then .delay
    else match intent with
      | .claim => .immediate
      | .follow => if live && mayFollow writers owner pending id then .delay else .ignore

def Window.plan (w : Window) (writers : List Nat) (id : Nat) (intent : Option Intent) :=
  decideReport w.state.policy writers w.state.owner (w.pending.map Pending.id) true id intent

def Window.claim (w : Window) (id : Nat) (r : Report) (running resized : Bool) : Window × Bool :=
  let recorded := w.state.record id r.dimensions
  let target := if running then recorded.select (.viewer id) r.dimensions else recorded
  let changed := decide (recorded.viewers ≠ w.state.viewers) || w.pending.any Pending.recorded ||
    (running && (resized || decide (target.owner ≠ w.state.owner)))
  (⟨target, none, w.armed⟩, changed)

def Window.receive (w : Window) (writers : List Nat) (id : Nat) (intent : Option Intent)
    (r : Report) (running resized : Bool) : Window × Bool × Bool :=
  match w.plan writers id intent with
  | .ignore => (w, false, false)
  | .delay => let (next, arm) := w.submit id r; (next, arm, false)
  | .immediate => let (next, send) := w.claim id r running resized; (next, false, send)

theorem follow (w : Window) (writers : List Nat) (id : Nat) (latest : w.state.policy = .latest) :
    w.plan writers id (some .follow) = .delay ↔
      id ∈ writers ∧ (w.state.owner = some id ∨ (w.state.owner = none ∧ ∀ k ∈ writers, k = id)) ∧
        ∀ p ∈ w.pending, p.id = id := by
  cases h : w.pending <;> simp [Window.plan, decideReport, latest, mayFollow, h] <;> grind

theorem blocked (w : Window) (writers : List Nat) (id : Nat) (r : Report) (running resized : Bool)
    (latest : w.state.policy = .latest) (other : ∃ p ∈ w.pending, p.id ≠ id) :
    w.receive writers id (some .follow) r running resized = (w, false, false) := by
  obtain ⟨p, hp, different⟩ := other
  change w.pending = some p at hp
  simp [Window.receive, Window.plan, decideReport, latest, mayFollow, hp, different]

theorem immediate (w : Window) (writers : List Nat) (id : Nat) (r : Report) (running resized : Bool)
    (latest : w.state.policy = .latest) (writer : id ∈ writers) :
    w.receive writers id (some .claim) r running resized =
      ((w.claim id r running resized).1, false, (w.claim id r running resized).2) := by
  simp [Window.receive, Window.plan, decideReport, latest, writer]

theorem ordinary (w : Window) (writers : List Nat) (id : Nat) (intent : Intent) (r : Report)
    (running resized : Bool) (policy : w.state.policy ≠ .latest) (writer : id ∈ writers) :
    w.receive writers id (some intent) r running resized = w.receive writers id none r running resized := by
  simp [Window.receive, Window.plan, decideReport, policy, writer]

theorem drag :
    let small : Dimensions := ⟨80, 24⟩
    let large : Dimensions := ⟨110, 32⟩
    let r : Report := ⟨large, none, none, none⟩
    let clients : List Viewer := [⟨1, some small⟩, ⟨2, none⟩]
    let w : Window := ⟨⟨small, .latest, clients, none⟩, none, false⟩
    let queued : Window := ⟨{w.state with viewers := [⟨1, some large⟩, ⟨2, none⟩]}, some ⟨1, r, true⟩, true⟩
    let owned : Window := {w with state.owner := some 1}
    let next : Window := {queued with state.owner := some 1}
    owned.receive [1, 2] 1 (some .follow) r true false = (next, true, false) ∧
      w.receive [1] 1 (some .follow) r true false = (queued, true, false) ∧
      w.receive [1, 2] 1 (some .follow) r true false = (w, false, false) ∧
      queued.wake true = (⟨{next.state with current := large}, none, false⟩, [large]) := by decide

theorem handoff :
    let d : Dimensions := ⟨80, 24⟩
    let r : Report := ⟨d, none, none, none⟩
    let s : State := ⟨d, .latest, [⟨1, some d⟩, ⟨2, some d⟩], some 2⟩
    let w : Window := ⟨s, none, false⟩
    let moved : Window := {w with state.owner := some 1}
    let recorded := s.record 1 ⟨110, 32⟩
    let pending : Window := ⟨recorded, some ⟨1, {r with dimensions := ⟨110, 32⟩}, true⟩, true⟩
    w.receive [1, 2] 1 (some .follow) r true false = (w, false, false) ∧
    w.receive [1, 2] 1 (some .claim) r true false = (moved, false, true) ∧
    moved.receive [1, 2] 1 (some .claim) r true false = (moved, false, false) ∧
    pending.receive [1, 2] 2 (some .follow) r true false = (pending, false, false) ∧
    pending.receive [1, 2] 2 (some .claim) r false false = (⟨recorded, none, true⟩, false, true) := by decide

end V2.Size

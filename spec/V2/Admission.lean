import V2.AttachmentEnd

namespace V2.Admission

inductive Source where
  | launch
  | request (id : String)
  | automatic (id : String)
  | wake (id : String) (afterSleep : Nat)
  deriving DecidableEq, Repr

def Source.target : Source → Option String
  | .launch | .automatic _ => none
  | .request id | .wake id _ => some id

structure Token where
  taken : Nat
  done : Option Nat
  dropped : Option Nat
  deriving DecidableEq, Repr

def Token.held (t : Token) (pos : Nat) :=
  decide (t.taken ≤ pos) && !t.dropped.any (· ≤ pos)

structure Token.Ordered (t : Token) : Prop where
  work : ∀ f ∈ t.done, t.taken ≤ f
  release : ∀ d ∈ t.dropped, ∃ f ∈ t.done, f < d

structure Join where
  id : String
  lock : Nat
  token : Token
  deriving DecidableEq, Repr

structure Attempt where
  source : Source
  parent : Token
  checked : Option Nat
  busy : Option Nat
  child : Option Join
  deriving DecidableEq, Repr

def Attempt.Admitted (a : Attempt) (closed : Nat) :=
  ∃ c ∈ a.checked, c < closed

structure Attempt.Ordered (a : Attempt) (closed : Nat) : Prop where
  wake : ∀ id pos, a.source = .wake id pos → pos ≤ a.parent.taken
  token : a.parent.Ordered
  precheck : ∀ c ∈ a.checked, a.parent.taken < c
  finish : ∀ f ∈ a.parent.done, ∃ c ∈ a.checked, c ≤ f
  probe : ∀ lock ∈ a.busy, a.Admitted closed ∧ a.source.target.isSome
  spawn : ∀ j ∈ a.child, a.busy = some j.lock ∧ a.source.target = some j.id ∧
    (∃ c ∈ a.checked, c < j.token.taken) ∧ j.token.Ordered
  transfer : ∀ lock ∈ a.busy, ∀ f ∈ a.parent.done, ∃ j ∈ a.child, j.token.taken < f

def Attempt.held (a : Attempt) (pos : Nat) :=
  a.parent.held pos || a.child.any (fun j => j.token.held pos)

def Attempt.Settled (a : Attempt) (pos : Nat) :=
  (∃ f ∈ a.parent.done, f ≤ pos) ∧
  ∀ lock ∈ a.busy, ∃ j ∈ a.child, a.source.target = some j.id ∧ j.lock = lock ∧
    ∃ f ∈ j.token.done, f ≤ pos

theorem precheck (a : Attempt) (closed c : Nat) (ordered : a.Ordered closed)
    (observed : c ∈ a.checked) :
    a.parent.held c ∧ (a.Admitted closed ↔ c < closed) := by
  have check := ordered.precheck c observed
  have later (d) (hd : d ∈ a.parent.dropped) : c < d := by
    obtain ⟨f, hf, lt⟩ := ordered.token.release d hd
    obtain ⟨k, hk, le⟩ := ordered.finish f hf
    have eq := Option.some.inj (observed.symm.trans hk)
    omega
  rw [Option.mem_def] at observed
  cases e : a.parent.dropped with
  | none => simp [Token.held, e, Attempt.Admitted, observed, Nat.le_of_lt check]
  | some d =>
    have lt := later d e
    simp [Token.held, e, Attempt.Admitted, observed, Nat.le_of_lt check, lt]

private theorem noChild (a : Attempt) (closed : Nat) (ordered : a.Ordered closed)
    (idle : a.busy = none) : a.child = none := by
  cases e : a.child with
  | none => rfl
  | some j => cases idle.symm.trans (ordered.spawn j e).1

private theorem noJoin (a : Attempt) (closed : Nat) (ordered : a.Ordered closed)
    (skip : ¬a.Admitted closed ∨ a.source.target = none) :
    a.busy = none ∧ a.child = none := by
  have idle : a.busy = none := by
    cases e : a.busy with
    | none => rfl
    | some lock =>
      obtain ⟨openAtCheck, target⟩ := ordered.probe lock e
      rcases skip with h | h
      · exact (h openAtCheck).elim
      · simp [h] at target
  exact ⟨idle, noChild a closed ordered idle⟩

theorem rejected (a : Attempt) (closed : Nat) (ordered : a.Ordered closed)
    (late : closed ≤ a.parent.taken) :
    ¬a.Admitted closed ∧ a.busy = none ∧ a.child = none := by
  have no : ¬a.Admitted closed := by
    rintro ⟨c, hc, before⟩
    have check := ordered.precheck c hc
    omega
  exact ⟨no, noJoin a closed ordered (.inl no)⟩

theorem request (a : Attempt) (closed c : Nat) (ordered : a.Ordered closed)
    (observed : c ∈ a.checked) (status : Option Status) :
    let reply := AttachmentEnd.removeGuard (decide (closed ≤ c)) status
    (a.Admitted closed → reply = AttachmentEnd.removeGuard false status) ∧
    (¬a.Admitted closed → reply = some .internal) := by
  simp only [(precheck a closed c ordered observed).2, Nat.not_lt]
  constructor
  · intro early
    rw [decide_eq_false (Nat.not_le_of_gt early)]
  · intro late
    rw [decide_eq_true late]
    rfl

theorem automatic (a : Attempt) (closed c : Nat) (ordered : a.Ordered closed)
    (observed : c ∈ a.checked) (id : String) (ending : a.source = .automatic id)
    (published : Nat) (first : published < a.parent.taken)
    (screen batch : Nat) (status : Exit) :
    let calls := Lifecycle.endPlan screen batch id .remove (decide (closed ≤ c)) status
    published < c ∧ a.busy = none ∧ a.child = none ∧
      (a.Admitted closed → calls = [.pending batch, .exited id status, .erase id, .defer id]) ∧
      (¬a.Admitted closed → calls = [.pending batch, .exited id status]) := by
  obtain ⟨idle, child⟩ := noJoin a closed ordered (.inr (by rw [ending]; rfl))
  refine ⟨Nat.lt_trans first (ordered.precheck c observed), idle, child, ?_⟩
  simp only [(precheck a closed c ordered observed).2, Nat.not_lt]
  constructor
  · intro early
    simp [Lifecycle.endPlan, Nat.not_le_of_gt early]
  · intro late
    simp [Lifecycle.endPlan, late]

theorem expiry (a : Attempt) (closed c : Nat) (ordered : a.Ordered closed)
    (observed : c ∈ a.checked) (id : String) (wake : Nat) (timer : a.source = .wake id wake)
    (now deadline : Nat) (elapsed : deadline ≤ now) (erase : Bool) :
    (∀ pos < wake, a.parent.held pos = false) ∧
    (AttachmentEnd.due (decide (closed ≤ c)) now (.defer deadline erase) ↔ a.Admitted closed) := by
  constructor
  · intro pos before
    have later := ordered.wake id wake timer
    simp [Token.held, show ¬a.parent.taken ≤ pos by omega]
  · rw [(precheck a closed c ordered observed).2]
    simp [AttachmentEnd.due, elapsed]

theorem grace (a timer : Attempt) (closed : Nat) (ordered : a.Ordered closed)
    (later : timer.Ordered closed) (id : String) (wake d : Nat)
    (scheduled : a.source = .automatic id ∨ (a.source = .request id ∧ a.busy = none))
    (released : d ∈ a.parent.dropped) (sleep : timer.source = .wake id wake) :
    ∀ pos, d ≤ pos → pos < wake → a.held pos = false ∧ timer.held pos = false := by
  intro pos returned sleeping
  have idle : a.busy = none := by
    rcases scheduled with auto | explicit
    · exact (noJoin a closed ordered (.inr (by rw [auto]; rfl))).1
    · exact explicit.2
  have done := noChild a closed ordered idle
  rw [Option.mem_def] at released
  have next := later.wake id wake sleep
  have early : ¬timer.parent.taken ≤ pos := by omega
  simp [Attempt.held, Token.held, released, returned, done, early]
  cases h : timer.child with
  | none => rfl
  | some j =>
    obtain ⟨c, hc, before⟩ := (later.spawn j h).2.2.1
    have start := later.precheck c hc
    simp [show ¬j.token.taken ≤ pos by omega]

theorem overlap (a : Attempt) (closed lock d : Nat) (ordered : a.Ordered closed)
    (busy : lock ∈ a.busy) (released : d ∈ a.parent.dropped) :
    ∃ j ∈ a.child, a.source.target = some j.id ∧ j.lock = lock ∧
      j.token.taken < d ∧ a.parent.held j.token.taken ∧ j.token.held j.token.taken := by
  obtain ⟨f, hf, lt⟩ := ordered.token.release d released
  obtain ⟨j, hj, early⟩ := ordered.transfer lock busy f hf
  obtain ⟨same, target, ⟨c, hc, first⟩, child⟩ := ordered.spawn j hj
  have start := Nat.lt_trans (ordered.precheck c hc) first
  have stop := Nat.lt_trans early lt
  refine ⟨j, hj, target, Option.some.inj (same.symm.trans busy), stop, ?_, ?_⟩
  · rw [Option.mem_def] at released
    simp [Token.held, Nat.le_of_lt start, released, stop]
  · have later (k) (hk : k ∈ j.token.dropped) : j.token.taken < k := by
      obtain ⟨x, hx, before⟩ := child.release k hk
      exact Nat.lt_of_le_of_lt (child.work x hx) before
    cases e : j.token.dropped with
    | none => simp [Token.held, e]
    | some k => simp [Token.held, e, later k e]

private theorem releasedBy (t : Token) (cut : Nat) (taken : t.taken ≤ cut)
    (empty : t.held cut = false) : ∃ d ∈ t.dropped, d ≤ cut := by
  simpa [Token.held, taken, Option.any_eq_true] using empty

private theorem staysReleased (t : Token) (cut pos : Nat) (taken : t.taken ≤ cut)
    (empty : t.held cut = false) (later : cut ≤ pos) : t.held pos = false := by
  obtain ⟨d, hd, earlier⟩ := releasedBy t cut taken empty
  rw [Option.mem_def] at hd
  simp [Token.held, hd, Nat.le_trans earlier later]

theorem laterToken (a : Attempt) (closed cut pos : Nat) (ordered : a.Ordered closed)
    (passed : closed ≤ cut) (empty : a.held cut = false) (later : cut ≤ pos)
    (active : a.held pos) :
    cut < a.parent.taken ∧ ¬a.Admitted closed ∧ a.busy = none ∧ a.child = none := by
  by_cases taken : a.parent.taken ≤ cut
  · simp only [Attempt.held, Bool.or_eq_false_iff] at empty
    have absent := staysReleased a.parent cut pos taken empty.1 later
    simp [Attempt.held, absent, Option.any_eq_true] at active
    obtain ⟨j, hj, live⟩ := active
    obtain ⟨d, hd, le⟩ := releasedBy a.parent cut taken empty.1
    obtain ⟨k, hk, _, _, lt, _⟩ := overlap a closed j.lock d ordered (ordered.spawn j hj).1 hd
    have same := Option.some.inj (hj.symm.trans hk)
    subst k
    have free := empty.2
    rw [hj] at free
    have gone := staysReleased j.token cut pos (by omega) free later
    simp [gone] at live
  · exact ⟨by omega, rejected a closed ordered (by omega)⟩

theorem drained (a : Attempt) (closed cut : Nat) (ordered : a.Ordered closed)
    (passed : closed ≤ cut) (empty : a.held cut = false) (accepted : a.Admitted closed) :
    a.Settled cut := by
  obtain ⟨c, hc, early⟩ := accepted
  have start := ordered.precheck c hc
  simp only [Attempt.held, Bool.or_eq_false_iff] at empty
  obtain ⟨d, hd, le⟩ := releasedBy a.parent cut (by omega) empty.1
  obtain ⟨f, hf, before⟩ := ordered.token.release d hd
  refine ⟨⟨f, hf, by omega⟩, ?_⟩
  intro lock h
  obtain ⟨j, hj, target, same, lt, _⟩ := overlap a closed lock d ordered h hd
  have absent := empty.2
  rw [Option.mem_def] at hj
  rw [hj] at absent
  obtain ⟨k, hk, stop⟩ := releasedBy j.token cut (by omega) absent
  obtain ⟨x, hx, done⟩ := (ordered.spawn j hj).2.2.2.release k hk
  exact ⟨j, hj, target, same, x, hx, by omega⟩

structure Wait where
  closed : Nat
  attempts : List Attempt
  cut : Nat
  returned : Option Nat
  deriving DecidableEq, Repr

def Wait.ready (w : Wait) :=
  decide (w.closed ≤ w.cut) && !w.attempts.any (·.held w.cut) && w.returned.any (w.cut ≤ ·)

def Wait.Ordered (w : Wait) := ∀ a ∈ w.attempts, a.Ordered w.closed

theorem pending (w : Wait) (ordered : w.Ordered) (a : Attempt) (member : a ∈ w.attempts)
    (started : a.parent.taken ≤ w.cut) (paused : a.checked = none ∨ a.parent.done = none) :
    w.ready = false := by
  have held : a.parent.dropped = none := by
    cases e : a.parent.dropped with
    | none => rfl
    | some d =>
      obtain ⟨f, hf, _⟩ := (ordered a member).token.release d e
      obtain ⟨c, hc, _⟩ := (ordered a member).finish f hf
      rcases paused with h | h
      · simp [h] at hc
      · simp [h] at hf
  have busy : w.attempts.any (·.held w.cut) = true :=
    List.any_eq_true.mpr ⟨a, member, by simp [Attempt.held, Token.held, held, started]⟩
  simp [Wait.ready, busy]

theorem afterWait (w : Wait) (ordered : w.Ordered) (ready : w.ready) :
    ∃ r ∈ w.returned, w.cut ≤ r ∧
      ∀ a ∈ w.attempts, a.Admitted w.closed → a.Settled w.cut := by
  simp [Wait.ready, Option.any_eq_true] at ready
  obtain ⟨⟨passed, empty⟩, r, hr, after⟩ := ready
  exact ⟨r, hr, after, fun a h => drained a w.closed w.cut (ordered a h) passed (empty a h)⟩

theorem transferred :
    let first : Attempt := ⟨.automatic "a", ⟨1, some 3, some 4⟩, some 2, none, none⟩
    let join : Join := ⟨"b", 42, ⟨8, some 12, some 13⟩⟩
    let direct : Attempt := ⟨.request "b", ⟨5, some 10, some 11⟩, some 6, some 42, some join⟩
    let timer : Attempt := ⟨.wake "a" 15, ⟨16, some 19, some 20⟩, some 18, none, none⟩
    let w : Wait := ⟨7, [first, direct, timer], 14, some 17⟩
    w.Ordered ∧ first.Admitted 7 ∧ direct.Admitted 7 ∧ ¬timer.Admitted 7 ∧
      direct.parent.held 8 ∧ join.token.held 8 ∧
      (∀ cut, 7 ≤ cut → cut < 13 → {w with cut}.ready = false) ∧
      w.ready ∧ timer.held 17 ∧ direct.Settled 14 := by
  dsimp only
  constructor
  · simp [Wait.Ordered]
    repeat' first | constructor | simp [Source.target, Attempt.Admitted] | decide
  · simp [Attempt.Admitted, Token.held, Wait.ready, Attempt.held, Attempt.Settled,
      Source.target]
    omega

end V2.Admission

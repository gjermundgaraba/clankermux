import V2.WaitDriver

namespace V2.Wait

structure Waited where
  reason : Fact
  «at» : Cursor
  deriving DecidableEq, Repr

abbrev Matcher := String → List UInt8 → Nat → Option (Nat × Nat)

def scan (matcher : Matcher) (before : Window) (output : Option Needle)
    (input : Option Chunk) : Window × Option (Nat × Nat) :=
  let chunk := input.getD ⟨before.scanned, []⟩
  let next := extend before chunk
  match output with
  | none => (before, none)
  | some (.literal n) => (next, (literal next.bytes n).map (fun i => (i, i + n.length)))
  | some (.regex pattern) =>
    let found := regex (matcher pattern) before chunk
    (if found.isNone then compact next else next, found)

structure Round where
  sample : Sample
  live : Option (History × Nat)
  removed : Bool
  marker : Nat → Nat
  stopNs : Nat
  notified : Bool

def turn (matcher : Matcher) (w : Arm) (timeout : Option Nat) (before : Window)
    (r : Round) : Window × Check :=
  let pass := observe w before r.sample r.live timeout
  let result := scan matcher before w.facts.output pass.chunk
  (result.1, resolve pass result.1 result.2 r.removed r.marker)

def finish : Check → Option (Except ErrorCode Waited)
  | .failed e => some (.error e)
  | .fired fact pos => some (.ok ⟨fact,pos⟩)
  | .pending _ => none

def ConsistentSample (before : Window) (s : Sample) : Option (History × Nat) → Prop
  | some (h, _) => s.current = h.cursor ∧ before.scanned ≤ h.bytes.length
  | none => s.ended = true

inductive Sampled (ceiling : Nat) (matcher : Matcher) (w : Arm) (timeout : Option Nat) :
    Window → List Round → Except ErrorCode Waited → Prop
  | last {before r result}
      (consistent : ConsistentSample before r.sample r.live)
      (time : Fits ceiling w r.sample timeout) (order : r.sample.nowNs ≤ r.stopNs)
      (checked : finish (turn matcher w timeout before r).2 = some result) :
      Sampled ceiling matcher w timeout before [r] result
  | step {before r next due follow rest result}
      (consistent : ConsistentSample before r.sample r.live)
      (time : Fits ceiling w r.sample timeout) (order : r.sample.nowNs ≤ r.stopNs)
      (pending : turn matcher w timeout before r = (next, .pending due))
      (wake : Ready r.notified follow.sample.nowNs due) (later : r.stopNs ≤ follow.sample.nowNs)
      (tail : Sampled ceiling matcher w timeout next (follow :: rest) result) :
      Sampled ceiling matcher w timeout before (r :: follow :: rest) result

def sampledRun (ceiling : Nat) (matcher : Matcher) (w : Arm) (timeout : Option Nat)
    (rounds : List Round) (result : Except ErrorCode Waited) : Prop :=
  Sampled ceiling matcher w timeout (initial w.after.offset) rounds result

theorem pendingFallback {m w t before r next due}
    (pending : turn m w t before r = (next, .pending due)) :
    fallback w r.sample t = .pending due := by
  simp only [turn, resolve, observe, Prod.mk.injEq] at pending
  grind [matchAt]

theorem noExtraCheck {ceiling matcher w rounds result}
    (done : sampledRun ceiling matcher w (some 0) rounds result) : rounds.length = 1 := by
  cases done with
  | last => rfl
  | step _ time _ pending _ _ _ =>
    have tooEarly := (timeoutBound (pendingFallback pending)).1
    have start := time.1
    omega

theorem expiredFinal {ceiling matcher w t before r follow rest result}
    (done : Sampled ceiling matcher w (some t) before (r :: follow :: rest) result)
    (expired : w.startedNs + 1000000 * t ≤ r.stopNs) : rest = [] := by
  cases done with
  | step _ _ _ _ _ later tail =>
    cases tail with
    | last => rfl
    | step _ _ _ pending _ _ _ =>
      have tooEarly := (timeoutBound (pendingFallback pending)).1
      omega

theorem timeoutAt {matcher w t before r next pos}
    (held : turn matcher w t before r = (next, .fired .timeout pos)) : pos = r.sample.current := by
  apply timeoutCursor (w := w) (t := t)
  simp only [turn, resolve, observe, Prod.mk.injEq] at held
  grind [matchAt]


theorem advances {matcher} {w : Arm} {t} {before : Window} {r : Round} {h : History} {ring needle}
    (output : w.facts.output = some needle) (live : r.live = some (h,ring))
    (current : before.scanned ≤ h.bytes.length) :
    (turn matcher w t before r).1.scanned = h.bytes.length := by
  have read : ∃ chunk, unscanned before.scanned ring h.bytes = some chunk :=
    ⟨_, ite_eq_right (Nat.not_lt.mpr current)⟩
  obtain ⟨chunk, read⟩ := read
  have trim (w : Window) : (compact w).scanned = w.scanned := by unfold compact; split <;> rfl
  have added : (extend before chunk).scanned = h.bytes.length := (noOverlap read).2.1
  simp only [turn,observe,live,output,read]
  cases needle <;> simp [scan, added]
  split <;> simp [trim, added]

theorem searched {matcher w t before r next pos needle}
    (output : w.facts.output = some needle) (valid : ConsistentSample before r.sample r.live)
    (held : turn matcher w t before r = (next, .fired .timeout pos)) : pos.offset = next.scanned := by
  have sampled := timeoutAt held
  rcases r with ⟨s, _|⟨h, ring⟩, removed, marker, stop, notify⟩
  · have ended : s.ended = true := valid
    simp only [turn, resolve, observe, Prod.mk.injEq] at held
    grind [matchAt, fallback, remaining]
  obtain ⟨same, bound⟩ := valid
  have endPos := advances (matcher := matcher) (t := t)
    (r := ⟨s, some (h,ring), removed, marker, stop, notify⟩) output rfl bound
  rw [held] at endPos
  rw [sampled,same]
  exact endPos.symm

theorem eviction :
    let h : History := ((⟨[65,66],[]⟩ : History).mark (.resized 80 24)).mark (.resized 90 24)
    let hit : Cursor := ⟨1, markerAt h 2 1 1⟩
    let applied : Cursor := ⟨1, 0⟩
    let lost := h.minimumTail 2 1
    hit = ⟨1, 1⟩ ∧ anchor h.cursor (some hit) = .ok hit ∧
    ¬ h.Genuine hit ∧ h.bootstrap lost (some hit) = .resume hit ∧
    h.Genuine applied ∧ h.bootstrap lost (some applied) = .snapshot h.cursor := by
  simp [anchor, History.cursor, History.Genuine, History.bootstrap, Cursor.covers,
    History.mark, markerAt, History.minimumTail]
end V2.Wait

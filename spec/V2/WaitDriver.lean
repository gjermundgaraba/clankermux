import V2.Decision

namespace V2.Wait

def Fits (ceiling : Nat) (w : Arm) (s : Sample) (timeout : Option Nat) : Prop :=
  w.startedNs ≤ s.nowNs ∧ s.lastOutputNs ≤ s.nowNs ∧ s.nowNs ≤ ceiling ∧
  (∀ d ∈ due w.startedNs timeout, d ≤ ceiling) ∧
  (∀ q ∈ due (max w.startedNs s.lastOutputNs) w.facts.quietMs, q ≤ ceiling)

def Ready (notified : Bool) (now : Nat) (next : Option Nat) : Prop :=
  notified ∨ ∃ t ∈ next, t ≤ now

theorem timeoutBound {w s timeout next}
    (held : fallback w s (some timeout) = .pending next) :
    s.nowNs < w.startedNs + 1000000 * timeout ∧
      ∃ n ∈ next, s.nowNs < n ∧ n ≤ w.startedNs + 1000000 * timeout := by
  simp only [fallback, remaining] at held
  simp only [due, Option.map_some] at held
  split at held <;> try contradiction
  split at held <;> try contradiction
  split at held <;> try contradiction
  obtain ⟨q, d, rfl⟩ := stillPending held
  cases h : w.facts.quietMs <;> simp_all [earlier]
  omega

theorem zeroChecksOnce {w : Arm} {s : Sample} (time : w.startedNs ≤ s.nowNs)
    (window : Window) (chunk : Option Chunk) (found : Option (Nat × Nat)) (removed : Bool)
    (marker : Nat → Nat) (next : Option Nat) :
    resolve ⟨chunk, fallback w s (some 0)⟩ window found removed marker ≠ .pending next := by
  intro p
  cases removed <;> cases found <;> simp [resolve, matchAt] at p
  have := (timeoutBound p).1
  omega

theorem expiredWhileSearching {w s timeout next}
    (pending : fallback w s (some timeout) = .pending next)
    (stop : Nat) (elapsed : w.startedNs + 1000000 * timeout ≤ stop) :
    Ready false stop next ∧ ∀ (later : Sample) (recheck : Option Nat),
      stop ≤ later.nowNs → fallback w later (some timeout) ≠ .pending recheck := by
  obtain ⟨_,n,enabled,_,limit⟩ := timeoutBound pending
  refine ⟨Or.inr ⟨n, enabled, Nat.le_trans limit elapsed⟩, ?_⟩
  intro later recheck laterTime pendingAgain
  have := (timeoutBound pendingAgain).1
  omega

theorem exitWins {w s timeout} (ended : s.ended) (asked : w.facts.exited) :
    remaining w s timeout = .fired (.exited s.exit) s.current := by
  simp [remaining, ended, asked]

theorem statusOnly {w : Arm} {s : Sample} (plain : w.facts.output = none)
    (prompt : w.facts.prompt = false) (quiet : w.facts.quietMs = none)
    (notExit : w.facts.exited = false) (missing : status w s.records = none) :
    fallback w s none = .pending none := by
  have skip : s.prompts.find? (fun _ => false) = none := by simp [List.find?_eq_none]
  simp [skip, fallback, plain, prompt, quiet, notExit, missing, remaining, timer, due, earlier]

theorem heldCheck {w s timeout next} (pending : fallback w s timeout = .pending next) :
    ∀ t ∈ next, s.nowNs < t := by
  simp only [fallback, remaining] at pending
  split at pending <;> try contradiction
  split at pending <;> try contradiction
  split at pending <;> try contradiction
  obtain ⟨q,d,rfl⟩ := stillPending pending
  cases h : due (max w.startedNs s.lastOutputNs) w.facts.quietMs <;>
    cases h' : due w.startedNs timeout <;> simp_all [earlier]
  omega

end V2.Wait

import V2.WaitTrace
import V2.StreamSource

namespace V2.Wait

open StreamSource (State)

structure Cut where
  seen : State
  locked : State
  sample : Sample
  removed : Bool
  stopNs : Nat
  notified : Bool

def Cut.round (ring markers : Nat) (c : Cut) : Round :=
  ⟨c.sample, some (c.seen.history,ring), c.removed, markerAt c.locked.history ring markers,
    c.stopNs,c.notified⟩

structure Cut.Valid (ring markers : Nat) (c : Cut) : Prop where
  current : c.sample.current = c.seen.history.cursor
  ended : c.sample.ended = c.seen.exit.isSome
  exit : c.sample.exit = c.seen.exit
  prompts : ∀ p ∈ c.sample.prompts, p.offset ≤ c.seen.history.bytes.length ∧
    p.marker = markerAt c.seen.history ring markers p.offset

inductive Continuous (ring markers : Nat) : State → List Cut → Prop
  | nil {start} : Continuous ring markers start []
  | cons {start before during c rest}
      (observe : StreamSource.run start before = some c.seen)
      (scan : StreamSource.run c.seen during = some c.locked)
      (valid : c.Valid ring markers)
      (tail : Continuous ring markers c.locked rest) :
      Continuous ring markers start (c :: rest)

def Starts (arm : Arm) (s : State) : Prop :=
  (∃ events, StreamSource.run StreamSource.start events = some s) ∧
  arm.after.offset ≤ s.history.bytes.length ∧ arm.after.marker ≤ s.history.markers.length

def run (ring markers ceiling : Nat) (matcher : Matcher) (w : Arm) (timeout : Option Nat)
    (cuts : List Cut) (result : Except ErrorCode Waited) : Prop :=
  (∃ start, Starts w start ∧ Continuous ring markers start cuts) ∧
  sampledRun ceiling matcher w timeout (cuts.map (Cut.round ring markers)) result

private theorem markerPrefix {s t : State} {actions}
    (run : StreamSource.run s actions = some t) : s.history.markers <+: t.history.markers := by
  induction actions generalizing s with
  | nil => cases run; exact List.prefix_refl _
  | cons a rest ih =>
    obtain ⟨next,step,more⟩ := Option.bind_eq_some_iff.mp run
    apply List.IsPrefix.trans _ (ih more)
    obtain ⟨h,_|exit⟩ := s
    · cases a <;> simp only [StreamSource.step, Option.some.injEq] at step <;> subst next
      · exact List.prefix_refl _
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · contradiction

private theorem noMore {s t : State} {actions}
    (run : StreamSource.run s actions = some t) (ended : s.exit.isSome) : s = t := by
  cases actions with
  | nil => exact Option.some.inj run
  | cons a rest =>
    obtain ⟨h,_|exit⟩ := s
    · contradiction
    · contradiction

theorem grows {ring markers s c d rest}
    (trace : Continuous ring markers s (c :: d :: rest)) :
    c.seen.history.bytes <+: d.seen.history.bytes ∧ c.seen.history.markers <+: d.seen.history.markers ∧
    (c.sample.ended → c.seen = d.seen ∧ d.sample.ended ∧ d.sample.exit = c.sample.exit) := by
  cases trace with
  | @cons _ _ during _ _ _ scan cut tail =>
    cases tail with
    | @cons _ between _ _ _ observe _ cut' _ =>
      have transition : StreamSource.run c.seen (during ++ between) = some d.seen := by
        rw [StreamSource.run_append,scan,Option.bind_some,observe]
      refine ⟨⟨_,(StreamSource.streamBytes transition).symm⟩,markerPrefix transition,?_⟩
      intro ended
      have stop := cut.ended.symm.trans ended
      have equal := noMore transition stop
      rw [cut'.ended,cut'.exit,cut.exit,← equal]
      exact ⟨rfl,stop,rfl⟩

theorem relock {ring markers s c rest}
    (trace : Continuous ring markers s (c :: rest)) (valid : StreamSource.Valid s)
    (offset : Nat) :
    StreamSource.Valid c.locked ∧
    (c.locked.history.minimumTail ring markers).marker ≤ (c.round ring markers).marker offset ∧
    (c.round ring markers).marker offset ≤ c.locked.history.cursor.marker := by
  cases trace with
  | cons observe scan _ _ =>
    exact ⟨StreamSource.valid (StreamSource.valid valid observe) scan,
      markerBounds c.locked.history ring markers offset⟩

theorem single {ceiling matcher w t before} {r : Round} {result}
    (good : ConsistentSample before r.sample r.live)
    (time : Fits ceiling w r.sample t) (order : r.sample.nowNs ≤ r.stopNs) :
    Sampled ceiling matcher w t before [r] result ↔
      finish (turn matcher w t before r).2 = some result := by
  constructor
  · intro done; cases done with | last _ _ _ final => exact final
  · exact .last good time order

theorem longer {ceiling matcher w t before} {r : Round} {follow rest result}
    (good : ConsistentSample before r.sample r.live)
    (time : Fits ceiling w r.sample t) (order : r.sample.nowNs ≤ r.stopNs) :
    Sampled ceiling matcher w t before (r :: follow :: rest) result ↔
      let answer := turn matcher w t before r
      match answer.2 with
      | .pending due =>
        Ready r.notified follow.sample.nowNs due ∧ r.stopNs ≤ follow.sample.nowNs ∧
        Sampled ceiling matcher w t answer.1 (follow :: rest) result
      | _ => False := by
  constructor
  · intro done
    cases done with
    | step _ _ _ pending wake later tail =>
      simp only [pending]
      exact ⟨wake,later,tail⟩
  · generalize checked : turn matcher w t before r = answer
    obtain ⟨window,_|due|_⟩ := answer
    · exact False.elim
    · exact fun h => .step good time order checked h.1 h.2.1 h.2.2
    · exact False.elim

end V2.Wait

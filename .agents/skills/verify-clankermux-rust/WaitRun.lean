import WaitLeg

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision

namespace Wait

def execute (wake : Nat) (timeout : Option Std.U64) (w : Waiter) :
    List Leg → Result (Option (Except V2.ErrorCode V2.Wait.Waited))
  | [] => ok none
  | leg :: rest => do
    let pass ← w.observe leg.read.session (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·)))
    let (answer,next) ← w.resolve leg.locked.session pass
    let now := leg.cut.sample.nowNs
    let checked := outcome wake now answer
    match rest with
    | [] =>
      match checked with
      | some (.fired reason pos) => ok (some (.ok ⟨reason,pos⟩))
      | some (.failed code) => ok (some (.error code))
      | _ => ok none
    | follow :: tail =>
      match checked with
      | some (.pending due) =>
        let later := follow.cut.sample.nowNs
        if (leg.cut.notified ∨ due.any (· ≤ later)) ∧ leg.cut.stopNs ≤ later then
          execute wake timeout (shiftOrigin next (later-now)) (follow :: tail)
        else ok none
      | _ => ok none

def Timed (ceiling : Nat) (v : V2.Wait.Arm) (timeout : Option Std.U64) (leg : Leg) : Prop :=
  V2.Wait.Fits ceiling v leg.cut.sample (timeout.map UScalar.val) ∧
    leg.cut.sample.nowNs ≤ leg.cut.stopNs

private theorem ready (notified : Bool) (later : Nat) (due : Option Nat) :
    (notified ∨ due.any (· ≤ later)) ↔ V2.Wait.Ready notified later due := by
  cases due <;> simp [V2.Wait.Ready]

private theorem Active.output {compile matcher v now w before}
    (active : Active compile matcher v now w before) : ∃ needle, v.facts.output = some needle := by
  have used := active.uses
  unfold Uses at used
  have same := active.armed.1.2.2.2.2
  rcases h : v.facts.output with _|needle
  · split at used <;> simp_all
  · exact ⟨_,rfl⟩

private theorem compose {owner ring markers ceiling compile matcher v}
    {timeout : Option Std.U64} {w before result s}
    (legs : List Leg)
    (trace : V2.Wait.Continuous ring markers s (legs.map Leg.cut))
    (align : ∀ leg ∈ legs, leg.Align owner ring markers ∧ Timed ceiling v timeout leg)
    (bound : before.scanned ≤ s.history.bytes.length)
    (active : ∀ leg rest, legs = leg :: rest → Active compile matcher v leg.cut.sample.nowNs w before) :
    execute owner.wake timeout w legs = ok (some result) ↔
      V2.Wait.Sampled ceiling matcher v (timeout.map UScalar.val) before
        (legs.map (fun leg => leg.cut.round ring markers)) result := by
  induction legs generalizing w before s with
  | nil =>
    constructor
    · simp [execute]
    · intro done; cases done
  | cons leg rest ih =>
    have activeHere := active leg rest rfl
    have ⟨aligned,fit,order⟩ := align leg (by simp)
    cases trace with
    | cons observe scan valid trace =>
      let r := leg.cut.round ring markers
      have current : before.scanned ≤ leg.cut.seen.history.bytes.length := by
        rw [V2.StreamSource.streamBytes observe,List.length_append];omega
      have good : V2.Wait.ConsistentSample before r.sample r.live := ⟨valid.current,current⟩
      obtain ⟨pass,answer,next,read,resolve,_,law⟩ := aligned.check activeHere current timeout
      have ⟨observed,kept⟩ := law r.stopNs r.notified
      rw [← aligned.removed] at observed kept
      let answer' := V2.Wait.turn matcher v (timeout.map UScalar.val) before r
      change outcome leg.read.session.wake leg.cut.sample.nowNs answer = some answer'.2 at observed
      have wake : leg.read.session.wake = owner.wake := congrArg Binding.wake aligned.same.1
      rw [wake] at observed
      change ∀ due, answer'.2 = .pending due →
        Active compile matcher v leg.cut.sample.nowNs next answer'.1 at kept
      rw [execute]
      simp only [read,bind_ok,resolve,Aeneas.Std.uncurry,observed,List.map_cons]
      cases rest with
      | nil =>
        simp only [List.map_nil]
        rw [V2.Wait.single good fit order]
        unfold answer'
        cases (V2.Wait.turn matcher v (timeout.map UScalar.val) before r).2 <;>
          simp [V2.Wait.finish]
      | cons follow more =>
        simp only [List.map_cons]
        rw [V2.Wait.longer good fit order]
        unfold answer'
        cases decision : (V2.Wait.turn matcher v (timeout.map UScalar.val) before r).2 with
        | fired => simp [decision]
        | failed => simp [decision]
        | pending due =>
          simp only [decision]
          split
          · rename_i can
            have later := Nat.le_trans order can.2
            have nextActive : ∀ l ls, follow :: more = l :: ls →
                Active compile matcher v l.cut.sample.nowNs
                  (shiftOrigin next (follow.cut.sample.nowNs - leg.cut.sample.nowNs)) answer'.1 := by
              rintro _ _ h
              obtain ⟨rfl,rfl⟩ := List.cons.inj h
              exact (kept _ decision).shifted later
            obtain ⟨needle,output⟩ := activeHere.output
            have size : answer'.1.scanned ≤ leg.cut.locked.history.bytes.length := by
              have pos : answer'.1.scanned = leg.cut.seen.history.bytes.length :=
                V2.Wait.advances (r := r) (ring := ring) output rfl current
              rw [pos,V2.StreamSource.streamBytes scan,List.length_append];omega
            have wakeReady := (ready _ _ _).mp can.1
            have recurse := ih trace (fun l h => align l (List.mem_cons_of_mem _ h)) size nextActive
            exact recurse.trans ⟨fun h => ⟨wakeReady,can.2,h⟩,fun h => h.2.2⟩
          · rename_i cannot
            exact ⟨by simp, fun h => absurd ⟨(ready _ _ _).mpr h.1,h.2.1⟩ cannot⟩

theorem continuous {owner ring markers ceiling compile matcher v}
    {timeout : Option Std.U64} {w result s}
    (leg : Leg) (rest : List Leg)
    (start : V2.Wait.Starts v s)
    (trace : V2.Wait.Continuous ring markers s ((leg :: rest).map Leg.cut))
    (align : ∀ l ∈ leg :: rest, l.Align owner ring markers ∧ Timed ceiling v timeout l)
    (active : Active compile matcher v v.startedNs w (V2.Wait.initial v.after.offset)) :
    execute owner.wake timeout (shiftOrigin w (leg.cut.sample.nowNs - v.startedNs)) (leg :: rest) =
      ok (some result) ↔
    V2.Wait.run ring markers ceiling matcher v (timeout.map UScalar.val)
      ((leg :: rest).map Leg.cut) result := by
  have initial : ∀ l ls, leg :: rest = l :: ls →
      Active compile matcher v l.cut.sample.nowNs (shiftOrigin w (leg.cut.sample.nowNs - v.startedNs))
        (V2.Wait.initial v.after.offset) := by
    rintro _ _ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    exact active.shifted (align _ (by simp)).2.1.1
  rw [compose _ trace align start.2.1 initial]
  simp only [V2.Wait.run,V2.Wait.sampledRun,List.map_map,Function.comp_def]
  exact ⟨fun h => ⟨⟨s,start,trace⟩,h⟩, And.right⟩

theorem activeWait {compile matcher f facts} (valid : represents compile f facts)
    (supported : Supported compile matcher f) (after : StreamCursor) (now : Nat) :
    ∃ w, Waiter.new f after = ok w ∧
      Active compile matcher (V2.Wait.arm facts (StreamProof.cursor after) now) now w
        (V2.Wait.initial after.offset.val) := by
  obtain ⟨w,call,init,ready⟩ := arm valid after now
  obtain ⟨same,_,_,clock,scanned,_,writer,empty⟩ := init
  refine ⟨w,call,ready,by simp [clock],by rw [same];exact supported,?_⟩
  unfold Uses
  rw [same]
  unfold Supported at supported
  split at supported
  · rename_i needle _
    obtain ⟨p,defaultW,track⟩ := trackInitial after.offset needle.val supported.1
    simp only [Waiter.new,defaultW,bind_ok,tokio.time.instant.Instant.now,ok.injEq] at call
    subst w
    exact track
  · exact ⟨writer,empty⟩
  · contradiction

theorem activeSend {compile matcher f facts} (valid : represents compile f facts)
    (supported : Supported compile matcher f) {s : Session} {pos : StreamCursor}
    (current : s.cursor = ok pos) (now : Nat) :
    ∃ w, Waiter.for_send f s = ok w ∧
      Active compile matcher (V2.Wait.forSend facts (StreamProof.cursor pos) s.records.tick.val now)
        now w (V2.Wait.initial pos.offset.val) := by
  obtain ⟨w,call,active⟩ := activeWait valid supported pos now
  refine ⟨{w with status_since := s.records.tick},?_,?_,active.time,active.supported,active.uses⟩
  · simp [Waiter.for_send,Records.impl.tick,current,call]
  · exact ⟨active.armed.1,active.armed.2.1,rfl,active.armed.2.2.2⟩

end Wait

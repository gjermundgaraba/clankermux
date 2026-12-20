import Fallback

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

def prompts (live : Option Live) (marker : Nat → Nat) : List V2.Cursor :=
  (live.map (fun l => l.prompts.items)).getD [] |>.map
    (fun n => ⟨n.val,marker n.val⟩)

theorem promptSpec {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (live : Option Live) (marker : Nat → Nat) :
    (nextPrompt w live).map (fun n => (⟨n.val,marker n.val⟩ : V2.Cursor)) =
      (prompts live marker).find? (fun p => v.facts.prompt && v.after.offset < p.offset) := by
  obtain ⟨⟨_,p,_,_,_⟩,pos,_,_⟩ := armed
  cases live <;> cases h : v.facts.prompt <;>
    simp [nextPrompt, beyond, prompts, List.find?_map, p, h, ← pos, cursor]

def positionsFor (s : Session) (live : Option Live) (marker : Nat → Nat) :=
  ∀ l ∈ live, ∀ n : Std.U64, ∃ result,
    plain.decision.at s n = ok result ∧ cursor result = ⟨n.val, marker n.val⟩

theorem fallbackSpec {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    (s : Session) (key : Keyed s.records) (pos : StreamCursor) (live : Option Live) (timeout : Option Std.U64)
    (current : s.cursor = ok pos) (body : s.live = ok live)
    (marker : Nat → Nat) (positions : positionsFor s live marker) :
    ∃ out, w.fallback s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok out ∧
      outcome s.wake now out = some (V2.Wait.fallback v (sample s pos live now (prompts live marker))
        (timeout.map UScalar.val)) := by
  have deadline := lifting now w.started (timeout.map UScalar.val) nonnegative
  rw [armed.2.2.2] at deadline
  have prompt := promptSpec armed live marker
  have status := statusSpec armed s.records
  rw [fallback w s key pos live _ current body]
  simp only [V2.Wait.fallback, sample, ← prompt, ← status]
  cases hit : nextPrompt w live with
  | some off =>
    cases live with
    | none => simp [nextPrompt] at hit
    | some l =>
      obtain ⟨p, call, value⟩ := positions l rfl off
      refine ⟨_, by simp only [call,bind_ok]; rfl, by simp [outcome, value]⟩
  | none =>
    unfold fallbackRest
    cases firstRecord s.records w.status_since w.facts.status with
    | some r => exact ⟨_, rfl, rfl⟩
    | none =>
      have proof := remainingSpec armed nonnegative s pos live (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·)))
        (prompts live marker)
      rw [deadline] at proof
      exact ⟨_, rfl, proof⟩


abbrev Source := Option (V2.History × Nat)

def Observed (w : Waiter) (v : V2.Wait.Arm) (s : Session) (pos : StreamCursor)
    (live : Option Live) (now : Nat) (timeout : Option Std.U64) (raw : List Nat) (marker : Nat → Nat)
    (source : Source) : Prop :=
  ∃ o, w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok o ∧
    let pass := V2.Wait.observe v (view ⟨w.scanned,w.plain⟩ raw) (sample s pos live now (prompts live marker))
      source (timeout.map UScalar.val)
    o.output.map (fun p => chunk p.1 p.2) = pass.chunk ∧ outcome s.wake now o.fallback = some pass.fallback

theorem liveObserve {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    {s : Session} (key : Keyed s.records) {l : Live} (body : s.body = .Live l)
    {c count xs ms} (r : Reachable c count xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (timeout : Option Std.U64) (raw : List Nat) :
    ∃ pos, cursor pos = (history xs ms).cursor ∧
      Observed w v s pos (some l) now timeout raw (V2.Wait.markerAt (history xs ms) c.val count.val)
        (some (history xs ms,c.val)) := by
  obtain ⟨pos, current, value⟩ := liveCursor r fits s l body rfl
  have act : s.live = ok (some l) := by simp [plain.decision.Session.live,body]
  obtain ⟨out, got, fallback⟩ := fallbackSpec armed nonnegative s key pos (some l) timeout current act
    (V2.Wait.markerAt (history xs ms) c.val count.val) (fun _ _ off => livePosition r s l body rfl off)
  simp only [Option.map_map] at got
  refine ⟨pos, value, ?_⟩
  unfold Observed Waiter.observe
  have enabled := outputSome armed.1
  cases enabledRust : w.facts.output with
  | none =>
    rw [enabledRust] at enabled
    have disabled : v.facts.output = none := by simpa using enabled.symm
    refine ⟨⟨none, out⟩, ?_, ?_, fallback⟩
    · simp [Waiter.unscanned, enabledRust, entry.core.option.Option.as_ref,
        entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, got]
    · simp [V2.Wait.observe, disabled]
  | some n =>
    rw [enabledRust] at enabled
    obtain ⟨input,read,spec⟩ := unscanned r fits l.stream.ring.splitAt ⟨w.scanned,w.plain⟩ n
    have read' : w.unscanned s = ok input := by
      rw [← read]
      simp only [Waiter.unscanned, enabledRust, act, plain.Search.unscanned, Wait.armed,
        plain.Session.live, withSplit, entry.core.option.Option.as_ref, bind_ok,
        entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    refine ⟨⟨input,out⟩, by simp [got, read'], ?_, fallback⟩
    cases enabledSpec : v.facts.output with
    | none => simp [enabledSpec] at enabled
    | some n =>
      have same : byte = StreamProof.byte := by
        funext b
        apply UInt8.toBitVec_inj.mp
        change BitVec.ofNat 8 b.bv.toNat = b.bv
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simpa [V2.Wait.observe,enabledSpec,view,history, same] using spec

theorem parkedObserve {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    {s : Session} (key : Keyed s.records) {p : Parked} (body : s.body = .Parked p)
    (timeout : Option Std.U64) (raw : List Nat) :
    Observed w v s ⟨p.offset,p.marker⟩ none now timeout raw (fun _ => p.marker.val) none := by
  have act : s.live = ok none := by simp [plain.decision.Session.live,body]
  obtain ⟨out, got, fallback⟩ := fallbackSpec armed nonnegative s key _ none timeout (parkedCursor body) act
    (fun _ => p.marker.val) (by simp [positionsFor])
  simp only [Option.map_map] at got
  refine ⟨⟨none,out⟩, ?_, ?_, fallback⟩
  · cases h : w.facts.output <;>
      simp [Waiter.observe, Waiter.unscanned, got, h, act, entry.core.option.Option.as_ref,
        entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · cases h : v.facts.output <;> simp [V2.Wait.observe,h]

end Wait

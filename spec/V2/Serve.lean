import V2.Writer
import V2.SnapshotTransfer

namespace V2.Serve
open SnapshotTransfer

structure Pending where
  liveBytes : Nat
  afterGap : Bool

inductive Pull where
  | sent | wait (deadline : Nat) | idle | gap

inductive Next (E : Type) where
  | stop (ending : Option E)
  | tooSlow
  | history
  | sent
  | awaitDrain
  | awaitWake (deadline : Option Nat)
  | recover (fromOffset : Nat)

variable {E : Type}

def preflight (h : History) (lost atCursor : Cursor) (last : Option Nat) (now : Nat)
    (input : Option Nat) : Option Pull :=
  if atCursor.covers lost then
    (Server.burstDeadline last now atCursor.offset h.bytes.length
      (decide (atCursor.marker < h.markers.length)) input).map Pull.wait
  else some .gap

theorem urgent (h : History) (lost c : Cursor) (last : Option Nat) (now : Nat) (input : Option Nat)
    (kept : c.covers lost)
    (trigger : c.marker < h.markers.length ∨
      ∃ p, input = some p ∧ c.offset ≤ p ∧ p < h.bytes.length) :
    preflight h lost c last now input = none := by
  rw [preflight, ite_eq_left kept]
  rcases trigger with marker | ⟨p, off, lo, hi⟩ <;>
    cases last <;> simp [Server.burstDeadline, *]

def beforePull (close : Option (Option E)) (paused : Bool) (pending : Option Pending) :
    Option (Next E) :=
  match close with
  | some endFrame => some (.stop endFrame)
  | none =>
    if paused then some .awaitDrain
    else if pending.any (fun p => Server.historyDue p.liveBytes) then some .history
    else none

def afterPull (pending : Option Pending) (pull : Pull) (closed : Bool) (offset : Nat) : Next E :=
  match pull with
  | .sent => if closed then .stop none else .sent
  | .wait t => .awaitWake (some t)
  | .idle => if pending.isSome then .history else .awaitWake none
  | .gap => if pending.any (·.afterGap) then .tooSlow else .recover offset

def decideTurn (close : Option (Option E)) (paused : Bool) (pending : Option Pending)
    (pull : Pull) (closed : Bool) (offset : Nat) : Next E :=
  (beforePull close paused pending).getD (afterPull pending pull closed offset)

theorem loss (close : Option (Option E)) (queued : Nat) (p : Option Pending)
    (closed : Bool) (offset : Nat) :
    decideTurn close (Writer.paused queued) p .gap closed offset = .tooSlow ↔
      close = none ∧ queued ≤ Writer.highWater ∧
      ∃ x, p = some x ∧ x.liveBytes < 65536 ∧ x.afterGap := by
  cases close <;> cases p <;>
    simp [decideTurn, beforePull, afterPull, Writer.paused, Server.historyDue] <;>
    grind

inductive Signal (E : Type) where
  | close (ending : Option E)
  | drained
  | notified
  | timer (deadline : Nat)

inductive Outcome (E : Type) where
  | stop (ending : Option E)
  | retry

inductive Wins (ready : Signal E → Prop) : Next E → Signal E → Outcome E → Prop where
  | pressureClose {e} (h : ready (.close e)) : Wins ready .awaitDrain (.close e) (.stop e)
  | pressureClear (h : ready .drained) : Wins ready .awaitDrain .drained .retry
  | wakeClose {e t} (h : ready (.close e)) : Wins ready (.awaitWake t) (.close e) (.stop e)
  | change {t} (h : ready .notified) : Wins ready (.awaitWake t) .notified .retry
  | elapsed {t} (h : ready (.timer t)) : Wins ready (.awaitWake (some t)) (.timer t) .retry

theorem tie {ready : Signal E → Prop} {e t}
    (close : ready (.close e)) (change : ready .notified) (time : ready (.timer t)) :
    Wins ready (.awaitWake (some t)) (.close e) (.stop e) ∧
    Wins ready (.awaitWake (some t)) .notified .retry ∧
    Wins ready (.awaitWake (some t)) (.timer t) .retry :=
  ⟨.wakeClose close, .change change, .elapsed time⟩

inductive Attempt where
  | gap (fromOffset toOffset : Nat)
  | frame (value : Frame)

def recovery (fromOffset : Nat) (i : Image) (fs : List Frame) :=
  Attempt.gap fromOffset i.cut.offset :: fs.map Attempt.frame

theorem interrupted {i limit frames fromOffset seen}
    (good : Complete i limit frames)
    (pre : List.IsPrefix seen (recovery fromOffset i frames))
    (stopped : Attempt.frame .done ∉ seen) :
    seen = [] ∨ ∃ fs, seen = Attempt.gap fromOffset i.cut.offset :: fs.map Attempt.frame ∧
      (fs = [] ∨ fs.head? = some (.attached i.cut i.bytes.length)) ∧
      List.IsPrefix (fs.flatMap Frame.payload) i.bytes ∧
      ((Frame.ready ∉ fs ∧ ∀ e, Frame.stream e ∉ fs) ∨ ∃ n, InFlight i limit fs n) := by
  rcases List.prefix_cons_iff.mp pre with rfl | ⟨tail, rfl, h⟩
  · exact .inl rfl
  obtain ⟨fs, hfs, rfl⟩ := List.prefix_map_iff.mp h
  have missing : Frame.done ∉ fs := by simpa using stopped
  refine .inr ⟨fs, rfl, ?_, good.interrupt hfs missing⟩
  obtain ⟨_, _, ⟨_, _, _, _, rfl⟩, _, rfl⟩ := good
  rcases List.prefix_cons_iff.mp hfs with rfl | ⟨_, rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

end V2.Serve

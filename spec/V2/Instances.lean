import V2.Channels
import V2.Finality

namespace V2.Instances

open Channels

inductive Action where
  | opened (issuance : Nat)
  | frame (kind : FrameKind)

structure Observation where
  epoch : Epoch
  channel : BitVec 32
  action : Action

def install (i : Instance) : Observation := ⟨i.epoch, i.channel, .opened i.issuance⟩

def kind : FrameKind → Option StreamFrame
  | .output => some .output
  | .resized => some .resized
  | .exited => some .exited
  | _ => none

def atSlot (i : Instance) (e : Observation) : Option (Nat ⊕ StreamFrame) :=
  if e.epoch = i.epoch ∧ e.channel = i.channel then
    match e.action with
    | .opened n => some (.inl n)
    | .frame k => (kind k).map Sum.inr
  else none

abbrev State := Nat × Phase

def update (s : State) : Nat ⊕ StreamFrame → Option State
  | .inl n => some (n, initial)
  | .inr f => (step s.2 f).map (s.1, ·)

def scan (i : Instance) (s : State) (events : List Observation) : Option State :=
  (events.filterMap (atSlot i)).foldlM update s

theorem append (i : Instance) (s : State) (xs ys : List Observation) :
    scan i s (xs ++ ys) = (scan i s xs).bind fun t => scan i t ys := by
  simp [scan, List.foldlM_append]

theorem packets (i : Instance) (s : State) (events : List Observation) (frames : List StreamFrame)
    (visible : events.filterMap (atSlot i) = frames.map Sum.inr) :
    scan i s events = (run s.2 frames).map (s.1, ·) := by
  unfold scan
  rw [visible]
  clear visible
  induction frames generalizing s with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.foldlM_cons, update, run]
    cases h : step s.2 f with
    | none => rfl
    | some p => exact ih (s.1, p)

theorem segment (i : Instance) (s : State) (events : List Observation) (frames : List StreamFrame)
    (visible : events.filterMap (atSlot i) = frames.map Sum.inr) (legal : validStream frames) :
    ∃ p, run initial frames = some p ∧ scan i s (install i :: events) = some (i.issuance, p) := by
  obtain ⟨p, finish⟩ := Option.isSome_iff_exists.mp legal
  refine ⟨p, finish, ?_⟩
  have admitted : scan i s [install i] = some (i.issuance, initial) := by
    simp [scan, atSlot, install, update]
  change scan i s ([install i] ++ events) = _
  rw [append, admitted, Option.bind_some, packets i _ events frames visible]
  simp [finish]

theorem sealed (i : Instance) (noise : List Observation)
    (unchanged : ∀ e ∈ noise, atSlot i e = none) (k : FrameKind) (f : StreamFrame)
    (stream : kind k = some f) :
    scan i (i.issuance, .exited) (noise ++ [⟨i.epoch, i.channel, .frame k⟩]) = none := by
  have ignored : noise.filterMap (atSlot i) = [] := by
    exact List.filterMap_eq_nil_iff.mpr unchanged
  simp [scan, ignored, atSlot, stream, update, step]

theorem foreignInstall (i j : Instance) (other : j.epoch ≠ i.epoch ∨ j.channel ≠ i.channel) :
    atSlot i (install j) = none := by
  rcases other with e | c
  · simp [atSlot, install, e]
  · simp [atSlot, install, c]

theorem reuse (i : Instance) (later : Nat) (fresh : i.issuance < later) :
    let j := {i with issuance := later}
    i ≠ j ∧ scan i (i.issuance, .exited)
      [install j, ⟨i.epoch, i.channel, .frame .output⟩] = some (later, .streaming) := by
  refine ⟨fun same => (Nat.ne_of_lt fresh) (congrArg Instance.issuance same), ?_⟩
  simp [scan, atSlot, install, kind, update, initial, step]

def action : V2.Observation → Nat → Option Action
  | .opened _, n => some (.opened n)
  | .output _, _ => some (.frame .output)
  | .resized .., _ => some (.frame .resized)
  | .exited _, _ => some (.frame .exited)
  | .closed, _ => some (.frame .closed)
  | .snapshot, _ => some (.frame .snapshot)
  | .snapshotEnd, _ => some (.frame .snapshotEnd)
  | .gap, _ => some (.frame .gap)
  | .rejected, _ | .notRunning, _ => some (.frame .error)
  | .disconnect, _ => none

theorem ignore (i : Instance) (e : Epoch) (ch : BitVec 32) (k : FrameKind)
    (other : e ≠ i.epoch ∨ ch ≠ i.channel ∨ k ∉ [FrameKind.output, .resized, .exited]) :
    atSlot i ⟨e, ch, .frame k⟩ = none := by
  rcases other with diff | diff | kind
  · simp [atSlot, diff]
  · simp [atSlot, diff]
  · cases k <;> simp [atSlot, Instances.kind] at *

theorem typed (i : Instance) (observation : V2.Observation) (n : Nat) :
    (action observation n).bind (fun a => atSlot i ⟨i.epoch, i.channel, a⟩) =
      match observation with
      | .opened _ => some (.inl n)
      | o => (V2.project o).map Sum.inr := by
  cases observation <;> simp [atSlot, action, kind, V2.project]

theorem interrupted (i : Instance) (s : State) {events : List Observation} {frames : List StreamFrame}
    (visible : events.filterMap (atSlot i) = frames.map Sum.inr) (legal : validStream frames)
    (seen : List Observation) (part : List.IsPrefix seen events) :
    ∃ phase, scan i s (install i :: seen) = some (i.issuance, phase) := by
  obtain ⟨rest, rfl⟩ := part
  obtain ⟨_, _, tracked⟩ := segment i s _ _ visible legal
  rw [← List.cons_append, append] at tracked
  rw [List.filterMap_append] at visible
  obtain ⟨xs, _, _, lhs, _⟩ := List.append_eq_map_iff.mp visible
  have admitted : scan i s [install i] = some (i.issuance, initial) := by
    simp [scan, atSlot, install, update]
  have view : scan i s (install i :: seen) =
      (run initial xs).map (i.issuance, ·) := by
    change scan i s ([install i] ++ seen) = _
    rw [append, admitted, Option.bind_some, packets i _ seen xs lhs.symm]
  rw [view] at tracked ⊢
  cases h : run initial xs
  · simp [h] at tracked
  · exact ⟨_, rfl⟩

end V2.Instances

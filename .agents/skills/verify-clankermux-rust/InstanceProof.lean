import V2.Instances
import Finality

open Aeneas Aeneas.Std Result V2.Instances V2.Channels

namespace InstanceProof

def packet (epoch : Epoch) : entry.Trace → Option Observation
  | .Output ch .. => some ⟨epoch, ch.bv, .frame .output⟩
  | .Json .Exited ch _ => some ⟨epoch, ch.bv, .frame .exited⟩
  | .Json .Resized ch _ => some ⟨epoch, ch.bv, .frame .resized⟩
  | _ => none

inductive Interleave (i : Instance) : List entry.Trace → List Observation → Prop where
  | done : Interleave i [] []
  | here {f fs e es} : packet i.epoch f = some e →
      Interleave i fs es → Interleave i (f :: fs) (e :: es)
  | skip {fs e es} : atSlot i e = none → Interleave i fs es → Interleave i fs (e :: es)

theorem place {ch : Std.U32} {i : Instance} (same : ch.bv = i.channel)
    {fs : List entry.Trace} {frames : List V2.StreamFrame} {es : List Observation}
    (stream : fs.map (Finality.project ch) = frames.map some)
    (order : Interleave i fs es) : es.filterMap (atSlot i) = frames.map Sum.inr := by
  induction order generalizing frames with
  | done => simp at stream; simp [stream]
  | skip ignored _ ih => simp [ignored, ih stream]
  | @here f fs e es emitted _ ih =>
    cases frames with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨classified, rest⟩ := List.cons.inj stream
      have current : atSlot i e = some (.inr k) := by
        cases f with
        | Output c _ _ _ =>
          by_cases h : c = ch <;> simp [Finality.project, h] at classified
          subst c k
          cases Option.some.inj emitted
          simp [atSlot, kind, same]
        | Json t c b =>
          cases t <;> cases b <;> simp [Finality.project] at classified
          all_goals
            obtain ⟨rfl, rfl⟩ := classified
            cases Option.some.inj emitted
            simp [atSlot, kind, same]
      simp [current, ih rest]

def Checked (i : Instance) (channel : Std.U32) (before : State) (fs : List entry.Trace)
    (seen : List Observation) : Prop :=
    (∃ (frames : List V2.StreamFrame) (phase : V2.Phase),
      fs.map (Finality.project channel) = frames.map some ∧
      V2.run V2.initial frames = some phase ∧
      scan i before (install i :: seen) = some (i.issuance, phase)) ∧
    ∀ pfx, List.IsPrefix pfx seen →
      ∃ phase, scan i before (install i :: pfx) = some (i.issuance, phase)

theorem segment {s c l xs ms t batches} (r : Reachable c l xs ms s)
    (legal : Finality.Legal xs ms) (chain : Finality.Replay c l s xs ms t batches)
    (i : Instance) (same : t.channel.bv = i.channel)
    (before : State) (seen : List Observation)
    (order : Interleave i batches.flatten seen) :
    Checked i t.channel before batches.flatten seen := by
  obtain ⟨frames, observed, valid, _⟩ := Finality.replayFinality r legal chain
  have placed := place same observed order
  obtain ⟨phase, finish, checked⟩ := V2.Instances.segment i before _ _ placed valid
  exact ⟨⟨frames, phase, observed, finish, checked⟩, interrupted i before placed valid⟩

theorem present (epoch : Epoch) {ch : Std.U32} {n} {fs : List entry.Trace}
    {frames : List V2.StreamFrame} (observed : fs.map (Finality.project ch) = frames.map some) :
    Interleave ⟨epoch, ch.bv, n⟩ fs (fs.filterMap (packet epoch)) := by
  induction fs generalizing frames with
  | nil => exact .done
  | cons f fs ih =>
    cases frames with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨one, more⟩ := List.cons.inj observed
      have emitted : ∃ o, packet epoch f = some o := by
        cases f with
        | Output => exact ⟨_, rfl⟩
        | Json tag _ body =>
          cases tag <;> cases body <;> try contradiction
          all_goals exact ⟨_, rfl⟩
      obtain ⟨e, call⟩ := emitted
      rw [List.filterMap_cons, call]
      exact .here call (ih more)

def markerTags (ch : Std.U32) (fs : List entry.Trace) :=
  (fs.map (Finality.project ch)).filter (· != some .output)

theorem marked {ch l b xs ms fs} (proof : Consumes ch l b xs ms fs) :
    markerTags ch fs = ms.map (fun m => some (Finality.marker m.kind)) := by
  induction proof with
  | done => rfl
  | marker next _ _ ih =>
    unfold markerTags at *
    cases h : next.kind <;> simp [descriptor, record, h, Finality.project, Finality.marker, ih]
  | output _ _ _ _ _ ih =>
    unfold markerTags at *
    simp [Finality.project, ih]

namespace Example

def i : Instance := ⟨⟨1, 2⟩, 7, 0⟩

def noise : List Observation :=
  [⟨i.epoch, i.channel, .frame .open⟩, ⟨i.epoch, i.channel, .frame .error⟩,
   ⟨i.epoch, i.channel, .frame .gap⟩, ⟨i.epoch, i.channel, .frame .attached⟩,
   ⟨i.epoch, 9, .opened 1⟩, ⟨⟨1, 3⟩, i.channel, .opened 2⟩, ⟨⟨1, 3⟩, i.channel, .frame .exited⟩]

def bytes := [65#u8, 66#u8]
def size : Recorded := ⟨1, 1, .Resized 90#u16 24#u16⟩
def last : Recorded := ⟨2, 2, .Exited (.Code 7#i32)⟩
def atPoint (a : Std.U64) : entry.Task := ⟨⟨1#u64, a⟩, 1048576#usize, 7#u32⟩

theorem existsTrace :
    ∃ s first second,
      Reachable 2#usize 2#usize bytes [size] s ∧
      Finality.Replay 2#usize 2#usize s bytes [size] (atPoint 0#u64) [first] ∧
      Finality.Replay 2#usize 2#usize s bytes [size] (atPoint 1#u64) [second] ∧
      Consumes 7#u32 1048576 1 [66#u8] [size, last] first ∧
      Consumes 7#u32 1048576 1 [66#u8] [last] second ∧
      markerTags 7#u32 first = [some .resized, some .exited] ∧
      markerTags 7#u32 second = [some .exited] ∧
      let events := first.filterMap (packet i.epoch) ++ noise
      Interleave i first events ∧
      scan i (0, V2.initial) (install i :: events) = some (0, .exited) ∧
      scan i (0, .exited) (noise ++ [⟨i.epoch, i.channel, .frame .output⟩]) = none := by
  obtain ⟨s, first, second, history, replay, replay', left, right⟩ := Finality.Example.resumeWitness
  have r : Reachable 2#usize 2#usize bytes [size] s := history
  have run : Finality.Replay 2#usize 2#usize s bytes [size] (atPoint 0#u64) [first] := replay
  have legal : Finality.Legal bytes [size] := by simp [Finality.Legal, size]
  obtain ⟨fs, observed, _⟩ := Finality.replayFinality r legal run
  rw [List.flatten_singleton] at observed
  have quiet : ∀ e ∈ noise, atSlot i e = none := by
    intro e h
    simp only [noise, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have add {fs es} (placed : Interleave i fs es) : Interleave i fs (es ++ noise) := by
    induction placed with
    | done =>
      suffices ∀ xs, (∀ e ∈ xs, atSlot i e = none) → Interleave i [] xs from this noise quiet
      intro xs
      induction xs with
      | nil => exact fun _ => .done
      | cons x xs ih => exact fun ok => .skip (ok x (by simp)) (ih fun e h => ok e (by simp [h]))
    | skip eq _ ih => exact .skip eq ih
    | here eq _ ih => exact .here eq ih
  have order := add (present i.epoch (n := 0) observed)
  obtain ⟨⟨frames, phase, paired, finish, total⟩, _⟩ :=
    segment r legal run i rfl (0, V2.initial) _ (by rw [List.flatten_singleton]; exact order)
  have tags : markerTags 7#u32 first = [some .resized, some .exited] := marked left
  have exit : V2.StreamFrame.exited ∈ frames := by
    have found : some V2.StreamFrame.exited ∈ markerTags 7#u32 first := by rw [tags]; simp
    have seen := (List.mem_filter.mp found).1
    rw [List.flatten_singleton] at paired
    rw [← show 7#u32 = (atPoint 0#u64).channel from rfl] at paired
    rw [paired] at seen
    simpa using seen
  obtain ⟨pre, post, eq⟩ := List.append_of_mem exit
  rw [eq, V2.run_append] at finish
  have endPhase : phase = .exited := by
    cases h : V2.run V2.initial pre with
    | none => simp [h] at finish
    | some p =>
      cases p <;> cases post <;> simp [h, V2.run, V2.step] at finish
      exact finish.symm
  rw [endPhase] at total
  exact ⟨_, _, _, r, run, replay', left, right, tags, marked right, order, total,
    sealed i noise quiet .output _ rfl⟩

end Example
end InstanceProof

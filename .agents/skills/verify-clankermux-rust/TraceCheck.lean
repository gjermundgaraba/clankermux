import V2.FirstBad
import InstanceProof

open V2.Channels V2.Instances

namespace InstanceProof

inductive Across (epoch : Epoch) (channel : BitVec 32) : List Observation → Prop where
  | quiet {es} (ignored : ∀ e ∈ es, atSlot ⟨epoch, channel, 0⟩ e = none) :
      Across epoch channel es
  | join {earlier later s c l xs ms t batches} (before : Across epoch channel earlier)
      (r : Reachable c l xs ms s) (legal : Finality.Legal xs ms)
      (chain : Finality.Replay c l s xs ms t batches) (ch : t.channel.bv = channel)
      (n : Nat) (order : Interleave ⟨epoch, channel, n⟩ batches.flatten later) :
      Across epoch channel (earlier ++ install ⟨epoch, channel, n⟩ :: later)

theorem Across.accepted (i : Instance) {es : List Observation}
    (covered : Across i.epoch i.channel es) (prior : State) :
    ∃ after, scan i prior es = some after := by
  induction covered with
  | quiet ignored =>
    have empty : List.filterMap (atSlot i) _ = [] := List.filterMap_eq_nil_iff.mpr ignored
    exact ⟨prior, by rw [scan, empty]; rfl⟩
  | join before r legal chain ch n order ih =>
    obtain ⟨previous, ready⟩ := ih
    obtain ⟨_, phase, _, _, checked⟩ := (segment r legal chain ⟨i.epoch, i.channel, n⟩ ch previous _ order).1
    rw [append, ready]
    exact ⟨(n, phase), checked⟩

theorem exported (server : Nat) (batches : List (List (V2.Event × Nat)))
    (fit : ∀ x ∈ batches.flatten, x.1.channel < 2 ^ 32)
    (covered : ∀ conn ch, Across ⟨server, conn⟩ ch
      (batches.flatten.filterMap (V2.FirstBad.label server))) :
    V2.firstBad (batches.map (List.map Prod.fst)) = none := by
  rw [V2.FirstBad.allSlots server batches fit]
  rintro ⟨⟨srv, conn⟩, ch, n⟩ rfl
  exact Option.isSome_iff_exists.mpr (Across.accepted _ (covered conn ch) _)

end InstanceProof

open Aeneas Aeneas.Std

namespace InstanceProof.Example

def exportedTrace : List (List (V2.Event × Nat)) :=
  [[(⟨.opened .resume, 2, 7⟩, 0), (⟨.rejected, 3, 7⟩, 0)],
   [(⟨.resized 90 24, 2, 7⟩, 0), (⟨.gap, 2, 9⟩, 0), (⟨.output "B", 2, 7⟩, 0)],
   [(⟨.exited 7, 2, 7⟩, 0)]]

def observations := exportedTrace.flatten.filterMap (V2.FirstBad.label 1)

private theorem placed {fs} (used : Consumes 7#u32 1048576 1 [66#u8] [size, last] fs) :
    Interleave i fs observations.tail := by
  generalize hb : 1 = b at used
  generalize hx : [66#u8] = xs at used
  generalize hm : [size, last] = ms at used
  have one := congrArg List.length hx
  rw [List.length_singleton] at one
  refine Interleave.skip rfl ?_
  cases used with
  | done => contradiction
  | output left right pos _ more =>
    generalize advance : UScalar.val _ + (left.val ++ right.val).length = b at more
    cases more with
    | done => contradiction
    | output => simp only [List.length_append] at *; omega
    | marker m hit =>
      have e := congrArg Recorded.offset (List.cons.inj hm).1
      change 1 = m.offset.val at e
      omega
  | marker m _ more =>
    obtain ⟨h, eq⟩ := List.cons.inj hm
    have kind := congrArg Recorded.kind h
    change .Resized 90#u16 24#u16 = m.kind at kind
    refine Interleave.here ?_ ?_
    · rw [descriptor, ← kind]; rfl
    refine Interleave.skip rfl ?_
    cases more with
    | done => contradiction
    | marker n =>
      have e := congrArg Recorded.offset (List.cons.inj eq).1
      change 2 = n.offset.val at e
      omega
    | output l r _ _ done =>
      refine Interleave.here rfl ?_
      generalize advance : UScalar.val _ + (l.val ++ r.val).length = b at done
      cases done with
      | done => contradiction
      | output => simp only [List.length_append] at *; omega
      | marker n _ tail =>
        obtain ⟨h, rfl⟩ := List.cons.inj eq
        have e := congrArg Recorded.kind h
        change .Exited (.Code 7#i32) = n.kind at e
        refine Interleave.here ?_ ?_
        · rw [descriptor, ← e]; rfl
        cases tail with
        | done => exact .done
        | output => simp only [List.length_append] at *; omega

def Included (fs : List entry.Trace) :=
  observations = install i :: observations.tail ∧ Interleave i fs observations.tail ∧
  (∀ conn ch, Across ⟨1, conn⟩ ch observations) ∧
  V2.firstBad (exportedTrace.map (List.map Prod.fst)) = none

theorem included {s fs} (r : Reachable 2#usize 2#usize bytes [size] s)
    (run : Finality.Replay 2#usize 2#usize s bytes [size] (atPoint 0#u64) [fs])
    (used : Consumes 7#u32 1048576 1 [66#u8] [size, last] fs) : Included fs := by
  have order := placed used
  have covered (conn ch) : Across ⟨1, conn⟩ ch observations := by
    by_cases here : conn = 2 ∧ ch = 7
    · obtain ⟨rfl, rfl⟩ := here
      exact Across.join (earlier := []) (.quiet (by simp)) r (by simp [Finality.Legal, size])
        run rfl 0 (by rw [List.flatten_singleton]; exact order)
    apply Across.quiet
    intro e mem
    simp [observations, exportedTrace, V2.FirstBad.label, action] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [atSlot, V2.Instances.kind] <;> grind
  exact ⟨rfl, order, covered, exported 1 exportedTrace (by simp [exportedTrace]) covered⟩

end InstanceProof.Example

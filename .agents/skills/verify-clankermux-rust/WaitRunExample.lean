import WaitStart
import V2.WaitGrowthExample

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (history cursor)
open V2.Wait.Witness

namespace Wait.Example

private def owner : Binding := ⟨3, 7, "test", 1⟩

private def here (t : stream.Stream) : Lock :=
  ⟨3, 7, ⟨"test", none, none, 1, ⟨[],0#u64⟩, false, .Live ⟨t,⟨[],0⟩,0⟩⟩⟩

private def step (s : stream.Stream) (xs : List Std.U8) (now : Nat) (wake : Bool) : Leg :=
  ⟨live (xs.map StreamProof.byte) now wake, here s, here s⟩

private theorem aligned {xs t} (reach : Reachable 2#usize 0#usize xs [] t)
    (room : xs.length ≤ 2) (now : Nat) (wake : Bool) :
    (step t xs now wake).Align owner 2 0 := by
  let l : Live := ⟨t,⟨[],0⟩,0⟩
  have rep : Represents (here t).session l ⟨history xs [],none⟩ 2 0 :=
    ⟨rfl,rfl,rfl,2#usize,0#usize,xs,[],reach,rfl,rfl,rfl⟩
  refine ⟨⟨rfl,rfl⟩,id,?_,?_,?_,⟨l,rep,?_,?_⟩,rfl,⟨l,rep⟩⟩
  · simp [Keyed, ProgramProof.Keyed, asTable, step, here]
  · simp [step,live]; scalar_tac
  · simp [UScalar.inBounds,step,live]; scalar_tac
  · simp [l]
  · intro pos current
    simp only [step,live,sample,here,l,prompts,reports,instant,current]
    simp

private def literal : Facts :=
  ⟨false, some (.Text ⟨Slice.from [65#u8,66#u8] (by scalar_tac)⟩), none, false, none⟩

theorem acrossChecks :
    ∃ s a ab pos w sent,
      stream.Stream.new 2#usize 0#usize = ok s ∧
      s.append (Slice.from [65#u8] (by scalar_tac)) = ok a ∧
      a.append (Slice.from [66#u8] (by scalar_tac)) = ok ab ∧
      plain.decision.anchor (here s).session none = ok (.Ok pos) ∧ cursor pos = ⟨0,0⟩ ∧
      Waiter.new literal pos = ok w ∧ Waiter.for_send literal (here s).session = ok sent ∧
      ∀ waiter ∈ [w,sent], execute 1 none waiter [step a [65#u8] 0 true, step ab [65#u8,66#u8] 1 false] =
        ok (some (.ok ⟨.matched "AB" 0,⟨2,0⟩⟩)) := by
  obtain ⟨s,new⟩ := constructSuccess 2#usize 0#usize
  obtain ⟨a,first⟩ := appendSuccess (.start new)
    (Slice.from [65#u8] (by scalar_tac)) (by simp [UScalar.inBounds]) (by scalar_tac)
  have one := Reachable.append (.start new) first
  obtain ⟨ab,last⟩ := appendSuccess one
    (Slice.from [66#u8] (by scalar_tac)) (by simp [UScalar.inBounds])
    (by change UScalar.inBounds .Usize 2; scalar_tac)
  have valid : represents (fun _ => none) literal needle.facts := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have supports : Supported (fun _ => none) engine literal := by
    exact ⟨by change 0 < 2;decide,by change 2 ≤ 131073;decide⟩
  have start : Start (here s) V2.StreamSource.start 2 0 :=
    ⟨⟨[],rfl⟩,⟨⟨s,⟨[],0⟩,0⟩,rfl,rfl,rfl,2#usize,0#usize,[],[],.start new,rfl,rfl,rfl⟩,
      by simp [UScalar.inBounds,V2.StreamSource.start]⟩
  obtain ⟨sent,initSend,runSend⟩ := sendRun start valid supports 0
  obtain ⟨pos,w,atPos,exactPos,initWait,runWait⟩ :=
    waitRun start valid supports none 0 (after := ⟨0,0⟩) rfl
  refine ⟨s,a,ab,pos,w,sent,new,first,last,atPos,exactPos,initWait,initSend,?_⟩
  let left := step a [65#u8] 0 true
  let right := step ab [65#u8,66#u8] 1 false
  have agree : ∀ l ∈ [left,right], l.Align owner 2 0 ∧ Timed 1 needle none l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ⟨aligned one (by decide) _ _,
        by simp [Timed,left,step,live,V2.Wait.Fits,needle,V2.Wait.forSend,V2.Wait.due]⟩
    · exact ⟨aligned (one.append last) (by decide) _ _,
        by simp [Timed,right,step,live,V2.Wait.Fits,needle,V2.Wait.forSend,V2.Wait.due]⟩
  intro waiter selected
  have runs : Runs owner V2.StreamSource.start 2 0 engine needle waiter := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl|rfl
    · exact runWait
    · exact runSend
  have proof := (runs 1 none left [right] V2.Wait.Witness.split.1 agree _).mpr V2.Wait.Witness.split.2
  have shifted : shiftOrigin waiter (left.cut.sample.nowNs - needle.startedNs) = waiter := by
    simp [shiftOrigin,left,step,live,needle,V2.Wait.forSend]
  rw [shifted] at proof
  exact proof

end Wait.Example

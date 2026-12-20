import V2.WaitGrowth

namespace V2.Wait.Witness

private def sampleA : Round :=
  ⟨⟨⟨1,0⟩, [], [], false, none, 0, 0⟩, some (⟨[65],[]⟩,2), false,
    markerAt ⟨[65],[]⟩ 2 0, 0, true⟩

private def sampleXB : Round :=
  ⟨⟨⟨2,0⟩, [], [], false, none, 1, 1⟩, some (⟨[88,66],[]⟩,2), false,
    markerAt ⟨[88,66],[]⟩ 2 0, 1, false⟩

def needle : Arm :=
  forSend ⟨false,some (.literal [65,66]),none,false,none⟩ ⟨0,0⟩ 0 0

def engine : Matcher := fun _ _ _ => none
private def pending : Window := ⟨1,.ground,[65],[0]⟩

theorem spurious :
    sampledRun 1 engine needle none [sampleA,sampleXB] (.ok ⟨.matched "AB" 0,⟨2,0⟩⟩) ∧
      literal [65] [65,66] = none ∧ literal [88,66] [65,66] = none := by
  have first : turn engine needle none (initial 0) sampleA = (pending,.pending none) := by decide +kernel
  have last : (turn engine needle none pending sampleXB).2 =
      .fired (.matched "AB" 0) ⟨2,0⟩ := by decide +kernel
  refine ⟨.step ?_ ?_ (by decide +kernel) first (.inl rfl) (by decide +kernel)
    (.last ?_ ?_ (by decide +kernel) ?_),by decide +kernel⟩
  · simp [ConsistentSample,sampleA,initial,needle,forSend,History.cursor]
  · simp [Fits,sampleA,needle,forSend,due]
  · simp [ConsistentSample,sampleXB,pending,History.cursor]
  · simp [Fits,sampleXB,needle,forSend,due]
  · rw [last];rfl

theorem notGrowth {ring markers ceiling result} {a b : Cut}
    (first : a.seen.history.bytes = [65]) (second : b.seen.history.bytes = [88,66]) :
    ¬ run ring markers ceiling engine needle none [a,b] result := by
  rintro ⟨⟨_,_,trace⟩,_⟩
  have h := (grows trace).1
  rw [first,second] at h
  simp [List.prefix_iff_eq_take] at h

def live (bytes : List UInt8) (time : Nat) (notified : Bool) : Cut :=
  let s : StreamSource.State := ⟨⟨bytes,[]⟩,none⟩
  ⟨s,s,⟨s.history.cursor,[],[],false,none,time,time⟩,false,time,notified⟩

theorem split :
    let a := live [65] 0 true
    let ab := live [65,66] 1 false
    Continuous 2 0 StreamSource.start [a,ab] ∧
      run 2 0 1 engine needle none [a,ab] (.ok ⟨.matched "AB" 0,⟨2,0⟩⟩) := by
  intro a ab
  have trace : Continuous 2 0 StreamSource.start [a,ab] := by
    exact .cons (before := [.output [65]]) (during := []) rfl rfl
      ⟨rfl,rfl,rfl,by simp [a,live]⟩ (.cons (before := [.output [66]]) (during := []) rfl rfl
        ⟨rfl,rfl,rfl,by simp [ab,live]⟩ .nil)
  have first : turn engine needle none (initial 0) (a.round 2 0) = (pending,.pending none) := by decide +kernel
  have last : (turn engine needle none pending (ab.round 2 0)).2 =
      .fired (.matched "AB" 0) ⟨2,0⟩ := by decide +kernel
  refine ⟨trace,⟨StreamSource.start,⟨⟨[],rfl⟩,by decide +kernel⟩,trace⟩,?_⟩
  refine .step ?_ ?_ (by decide +kernel) first (.inl rfl) (by decide +kernel)
    (.last ?_ ?_ (by decide +kernel) ?_)
  · simp [ConsistentSample,a,live,Cut.round,initial,needle,forSend]
  · simp [Fits,a,live,Cut.round,needle,forSend,due]
  · simp [ConsistentSample,ab,live,Cut.round,pending]
  · simp [Fits,ab,live,Cut.round,needle,forSend,due]
  · rw [last];rfl

private def start : StreamSource.State := ⟨⟨[65],[]⟩,none⟩
private def changed : StreamSource.State := ⟨start.history.mark (.resized 90 24),none⟩
private def hit : Cut := ⟨start,changed,sampleA.sample,false,0,false⟩
private def target : Arm :=
  forSend ⟨false,some (.literal [65]),none,false,none⟩ ⟨0,0⟩ 0 0

theorem resize :
    run 2 1 1 engine target none [hit] (.ok ⟨.matched "A" 0,⟨1,1⟩⟩) ∧
      markerAt hit.seen.history 2 1 1 = 0 := by
  refine ⟨⟨⟨StreamSource.start,⟨⟨[],rfl⟩,by decide +kernel⟩,
    .cons (before := [.output [65]]) (during := [.resized 90 24]) rfl rfl
      ⟨rfl,rfl,rfl,by simp [hit,sampleA]⟩ .nil⟩,?_⟩,by decide +kernel⟩
  refine .last ?_ ?_ (by decide +kernel) ?_
  · simp [ConsistentSample,hit,Cut.round,sampleA,initial,target,forSend,History.cursor,start]
  · simp [Fits,hit,Cut.round,sampleA,target,forSend,due]
  · have h : (turn engine target none (initial 0) (hit.round 2 1)).2 =
        .fired (.matched "A" 0) ⟨1,1⟩ := by decide +kernel
    change finish (turn engine target none (initial 0) (hit.round 2 1)).2 = _
    rw [h];rfl

end V2.Wait.Witness

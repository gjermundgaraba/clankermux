import V2.Recorded

namespace V2.Tail

def NextReturnsMore (read : Nat → Except ErrorCode Page) : Prop :=
  ∀ after p q, read after = .ok p → p.complete = false →
    read p.nextOffset = .ok q → p.nextOffset < q.nextOffset ∨ q.text ≠ ""

def NoCharacter (bytes : List UInt8) : Prop :=
  ∀ i : Fin bytes.length, bytes.toByteArray.utf8DecodeChar? i.val = none

abbrev Window := List UInt8 → Except ErrorCode Page

def InvalidBytes (observe : Window) : Prop :=
  ∀ bytes p, NoCharacter bytes → observe bytes = .ok p →
    p.startOffset = 0 → p.nextOffset = bytes.length →
    p.text = String.ofList (bytes.map fun _ => '�')

def liveWindow (bytes : List UInt8) : Except ErrorCode Page :=
  live ⟨bytes, []⟩ bytes.length 0 17 16 true

def logWindow (bytes : List UInt8) : Except ErrorCode Page :=
  (Recorded.record (.ok ⟨.code 0, bytes.length, false, false⟩)
    (.opened bytes.length (some bytes)) 0 (some 17) 16).map Recorded.tail

theorem incompletePage :
    let source : History := ⟨[65,195], []⟩
    let read := fun after => live source 2 after 1 4 false
    read 0 = .ok ⟨"A", 0, 1, false, false⟩ ∧
    read 1 = .ok ⟨"", 1, 1, true, false⟩ ∧
    live source 2 0 2 4 false = .ok ⟨"A", 0, 1, true, false⟩ ∧
    live (source.write [169]) 2 1 1 4 false = .ok ⟨"é", 1, 3, true, false⟩ ∧
    ¬ NextReturnsMore read := by
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  have more := h 0 ⟨"A", 0, 1, false, false⟩ ⟨"", 1, 1, true, false⟩ rfl rfl rfl
  exact (Nat.lt_irrefl 1) (more.resolve_right (fun text => text rfl))

private theorem invalid (observe : Window) (observed :
    observe [224,128,128] = .ok ⟨"�",0,3,true,false⟩) :
    ¬ InvalidBytes observe := by
  intro h
  have bad : NoCharacter [224,128,128] := by unfold NoCharacter; decide +kernel
  have := h _ _ bad observed rfl rfl
  exact (by decide : "�" ≠ "���") this

theorem invalidCounterexample : ¬ InvalidBytes liveWindow ∧ ¬ InvalidBytes logWindow :=
  ⟨invalid _ rfl, invalid _ rfl⟩

theorem controlStrings (b : UInt8) :
    (∀ opener ∈ ([93,80,88,94,95] : List UInt8), EscapeState.step .escape opener = (false, .control)) ∧
    EscapeState.step .control b = (false, if b.toNat ∈ [7,24,26] then .ground
      else if b.toNat = 27 then .controlEscape else .control) ∧
    EscapeState.step .controlEscape 92 = (false, .ground) ∧
    (b.toNat ≠ 92 → EscapeState.step .controlEscape b = EscapeState.step .escape b) := by
  refine ⟨?_, ?_, rfl, fun h => by simp [EscapeState.step, h]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl
  · by_cases h : b.toNat = 27 <;> simp [EscapeState.step, h]
    split <;> rfl

theorem restartWindows :
    let input := [97,27,93,120,120,27,91,48,109,98,7,99]
    liveWindow input = .ok ⟨"abc",0,12,true,false⟩ ∧
    logWindow input = .ok ⟨"abc",0,12,true,false⟩ := by
  exact ⟨rfl, rfl⟩

end V2.Tail

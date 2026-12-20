import V2.Recorded

namespace V2.Tail

def NextReturnsMore (read : Nat → Except ErrorCode Page) : Prop :=
  ∀ after p q, read after = .ok p → p.complete = false →
    read p.nextOffset = .ok q → p.nextOffset < q.nextOffset ∨ q.text ≠ ""

def NoCharacter (bytes : List UInt8) : Prop :=
  ∀ i : Fin bytes.length, bytes.toByteArray.utf8DecodeChar? i.val = none

def Payload (body : List UInt8) : Prop :=
  (∀ b ∈ body, b ∉ ([7,24,26] : List UInt8)) ∧
    ∀ i : Fin body.length, body[i] = 27 → body[i.val + 1]? ≠ some 92

abbrev Window := List UInt8 → Except ErrorCode Page

def InvalidBytes (observe : Window) : Prop :=
  ∀ bytes p, NoCharacter bytes → observe bytes = .ok p →
    p.startOffset = 0 → p.nextOffset = bytes.length →
    p.text = String.ofList (bytes.map fun _ => '�')

def ControlStrings (observe : Window) : Prop :=
  ∀ (opener : UInt8) body stop p,
    opener ∈ ([93,80,88,94,95] : List UInt8) → Payload body →
    stop ∈ ([[7], [27,92], [24], [26]] : List (List UInt8)) →
    let bytes := [97,27,opener] ++ body ++ stop ++ [99]
    observe bytes = .ok p → p.startOffset = 0 → p.nextOffset = bytes.length →
    p.text = "ac"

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

private theorem restarted (observe : Window) (observed :
    observe [97,27,93,120,120,27,91,48,109,98,7,99] = .ok ⟨"abc",0,12,true,false⟩) :
    ¬ ControlStrings observe := by
  intro h
  have body : Payload [120,120,27,91,48,109,98] := by unfold Payload; decide +kernel
  have := h 93 _ [7] _ (by decide) body (by decide) observed rfl rfl
  exact (by decide : "abc" ≠ "ac") this

theorem invalidCounterexample : ¬ InvalidBytes liveWindow ∧ ¬ InvalidBytes logWindow :=
  ⟨invalid _ rfl, invalid _ rfl⟩

theorem controlCounterexample : ¬ ControlStrings liveWindow ∧ ¬ ControlStrings logWindow :=
  ⟨restarted _ rfl, restarted _ rfl⟩

end V2.Tail

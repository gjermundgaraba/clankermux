import V2.Stream

namespace V2.Wait

def markerAt (h : History) (ring markers offset : Nat) : Nat :=
  let floor := (h.minimumTail ring markers).marker
  floor + ((h.markers.drop floor).filter (fun m => decide (m.offset ≤ offset))).length

theorem floorBound (h : History) (ring markers : Nat) :
    (h.minimumTail ring markers).marker ≤ h.markers.length := by
  simp only [History.minimumTail, Nat.max_le]
  exact ⟨List.countP_le_length, Nat.sub_le ..⟩

theorem markerBounds (h : History) (ring markers offset : Nat) :
    let n := markerAt h ring markers offset
    (h.minimumTail ring markers).marker ≤ n ∧ n ≤ h.cursor.marker := by
  have floor := floorBound h ring markers
  have kept := List.length_filter_le (fun m : Marker => decide (m.offset ≤ offset))
    (h.markers.drop (h.minimumTail ring markers).marker)
  rw [List.length_drop] at kept
  simp only [markerAt, History.cursor]
  omega

end V2.Wait

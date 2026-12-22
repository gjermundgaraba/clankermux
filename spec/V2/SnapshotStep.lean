import V2.SnapshotTransfer

namespace V2.Client.SnapshotStep

inductive Reader where
  | native | web
  deriving DecidableEq

inductive Phase where
  | records | afterPage

inductive Rule where
  | header | payload | more (phase : Phase)

def rule (reader : Reader) (phase : Phase) (tag : Nat) :=
  match phase with
  | .records =>
    if tag = 3 then Rule.more .afterPage
    else if tag = 6 ∨ reader = Reader.native ∧ tag = 9 then .payload else .more .records
  | .afterPage =>
    if reader = Reader.native ∧ tag = 10 then .payload
    else if 1 ≤ tag ∧ tag ≤ (if reader = Reader.native then 9 else 7) then .header else .more .afterPage

structure Cut where
  next : Nat
  required : Nat
  deriving DecidableEq, Repr

def inspect (reader : Reader) (bytes : List UInt8) (phase : Phase) (pos : Nat) : Option Cut :=
  if pos + 10 ≤ bytes.length then
    match SnapshotTransfer.headerAt bytes pos with
    | none => none
    | some (tag,len) =>
      let stop := pos + 10 + len
      match rule reader phase tag with
      | .header => some ⟨pos,pos + 10⟩
      | .payload => if stop ≤ bytes.length then some ⟨stop,stop⟩ else none
      | .more following => if stop ≤ bytes.length then inspect reader bytes following stop else none
  else none
termination_by bytes.length - pos
decreasing_by omega

theorem bounds {reader bytes phase pos cut}
    (done : inspect reader bytes phase pos = some cut) :
    pos ≤ cut.next ∧ pos + 10 ≤ cut.required ∧ cut.required ≤ bytes.length ∧
    (cut.required = cut.next ∨ cut.required = cut.next + 10) ∧
    (phase = .records → pos < cut.next) := by
  rw [inspect] at done
  split at done
  · split at done
    · contradiction
    · dsimp only at done
      split at done
      · rename_i h
        cases done; simp
        refine ⟨by assumption,?_⟩
        intro eq
        simp [eq,rule] at h
        repeat split at h <;> try contradiction
      · split at done
        · cases done; simp; omega
        · contradiction
      · split at done
        · obtain ⟨_,_,_,_,_⟩ := bounds done
          exact ⟨by omega,by omega,by omega,by omega,by omega⟩
        · contradiction
  · contradiction
termination_by bytes.length - pos
decreasing_by omega

private theorem sameHeader (bytes : List UInt8) (pos n : Nat) (full : pos + 10 ≤ n) :
    SnapshotTransfer.headerAt (bytes.take n) pos = SnapshotTransfer.headerAt bytes pos := by
  unfold SnapshotTransfer.headerAt
  rw [List.drop_take]
  generalize bytes.drop pos = tail
  have room : n - pos = (n - pos - 10) + 10 := by omega
  rw [room]
  rcases tail with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem cutAt (reader : Reader) (bytes : List UInt8) (phase : Phase) (pos n : Nat) :
    inspect reader (bytes.take n) phase pos =
      (inspect reader bytes phase pos).filter (fun cut => decide (cut.required ≤ n)) := by
  have leMin (p q r : Nat) : p ≤ min q r ↔ p ≤ q ∧ p ≤ r := by omega
  by_cases full : pos + 10 ≤ n
  · rw [inspect,inspect,List.length_take,sameHeader bytes pos n full]
    simp only [leMin,full,true_and]
    split
    · split
      · rfl
      · rename_i tag len eq
        split
        · simp [Option.filter,full]
        · by_cases h : pos + 10 + len ≤ n <;> by_cases k : pos + 10 + len ≤ bytes.length <;>
            simp [h,k,Option.filter]
        · split <;> split
          · exact cutAt reader bytes _ _ n
          · omega
          · cases h : inspect reader bytes _ _ with
            | none => rfl
            | some c =>
              have := (bounds h).2.1
              simp [Option.filter,show ¬ c.required ≤ n by omega]
          · rfl
    · rfl
  · cases h : inspect reader bytes phase pos with
    | none => rw [inspect]; simp; omega
    | some c =>
      have := (bounds h).2.1
      rw [inspect]
      simp [Option.filter,show ¬ c.required ≤ n by omega,full,leMin]
termination_by bytes.length - pos
decreasing_by omega

def Cut.rebase (d : Nat) (c : Cut) : Cut := ⟨c.next - d, c.required - d⟩

theorem rebase (reader : Reader) (bytes : List UInt8) (phase : Phase) (pos d : Nat)
    (before : d ≤ pos) :
    inspect reader (bytes.drop d) phase (pos - d) =
      (inspect reader bytes phase pos).map (Cut.rebase d) := by
  have header : SnapshotTransfer.headerAt (bytes.drop d) (pos - d) =
      SnapshotTransfer.headerAt bytes pos := by
    simp only [SnapshotTransfer.headerAt, List.drop_drop, Nat.add_sub_of_le before]
  have le (n : Nat) : pos - d + 10 + n ≤ bytes.length - d ↔ pos + 10 + n ≤ bytes.length := by omega
  have room : pos - d + 10 ≤ bytes.length - d ↔ pos + 10 ≤ bytes.length := by omega
  rw [inspect, inspect, List.length_drop, header]
  simp only [room]
  split
  · split
    · rfl
    · rename_i tag len _
      have stop : pos - d + 10 + len = pos + 10 + len - d := by omega
      simp only [le]
      split
      · simp [Cut.rebase, show pos - d + 10 = pos + 10 - d by omega]
      · split <;> simp [Cut.rebase, stop]
      · split
        · rw [stop]
          exact rebase reader bytes _ _ d (by omega)
        · rfl
  · rfl
termination_by bytes.length - pos
decreasing_by omega

theorem stable {reader bytes phase pos cut}
    (done : inspect reader bytes phase pos = some cut) (extra : List UInt8) :
    inspect reader (bytes ++ extra) phase pos = some cut := by
  have same := cutAt reader (bytes ++ extra) phase pos bytes.length
  rw [List.take_left,done] at same
  cases h : inspect reader (bytes ++ extra) phase pos with
  | none => simp [h] at same
  | some next =>
    rw [h,Option.filter] at same
    split at same
    · exact same.symm
    · contradiction

open SnapshotTransfer

theorem received {i limit frames observed} (complete : Complete i limit frames)
    (seen : List.IsPrefix observed frames) (reader : Reader) (pos : Nat) :
    let buffer := observed.flatMap Frame.payload
    inspect reader buffer .records pos =
      (inspect reader i.bytes .records pos).filter (fun cut => decide (cut.required ≤ buffer.length)) := by
  intro buffer
  obtain ⟨rest, rfl⟩ := seen
  have source := complete.conserves.1
  rw [List.flatMap_append] at source
  have cut := cutAt reader i.bytes .records pos buffer.length
  have same : i.bytes.take buffer.length = buffer := by rw [← source]; exact List.take_left
  rw [same] at cut
  exact cut

private def sample (tag : UInt8) := [tag,0,1,0,0,0,0,0,0,0,65]

theorem images :
    let page := sample 3
    let image := sample 9
    let graphics := page ++ sample 10
    let next := List.take 10 (sample 6)
    inspect .native image .records 0 = some ⟨11,11⟩ ∧
    inspect .web image .records 0 = none ∧
    inspect .native (page ++ next) .records 0 = some ⟨11,21⟩ ∧
    inspect .native (graphics.take 21) .records 0 = none ∧
    inspect .native graphics .records 0 = some ⟨22,22⟩ ∧
    inspect .web graphics .records 0 = none ∧
    inspect .web (graphics ++ next) .records 0 = some ⟨22,32⟩ := by
  decide +kernel

theorem retained (prior chunk : List UInt8) {base nextRecord pos : Nat}
    (consumed : nextRecord ≤ pos) (available : base + pos ≤ prior.length) :
    let kept := prior.drop (base + nextRecord) ++ chunk
    kept = (prior ++ chunk).drop (base + nextRecord) ∧
    kept.drop (pos - nextRecord) = prior.drop (base + pos) ++ chunk := by
  intro kept
  have enough : pos - nextRecord ≤ (prior.drop (base + nextRecord)).length := by
    rw [List.length_drop]; omega
  unfold kept
  rw [List.drop_append_of_le_length enough, List.drop_drop, List.drop_append_of_le_length (by omega),
    Nat.add_assoc, Nat.add_sub_of_le consumed]
  exact ⟨rfl,rfl⟩

theorem retainedHeader :
    let prior := sample 3 ++ (sample 6).take 10
    inspect .native prior .records 0 = some ⟨11,21⟩ ∧
    inspect .native (prior.drop 11) .records 0 = none ∧
    inspect .native (prior.drop 11 ++ [65]) .records 0 = some ⟨11,11⟩ ∧
    inspect .native (prior.drop 21 ++ [65]) .records 0 = none := by
  decide +kernel

end V2.Client.SnapshotStep

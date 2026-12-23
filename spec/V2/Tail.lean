import V2.Stream
import V2.Wait
import V2.Json
import V2.Limits
import V2.Errors

namespace V2.Tail

structure Page where
  text : String
  startOffset : Nat
  nextOffset : Nat
  complete : Bool
  truncated : Bool
  deriving DecidableEq, Repr

structure Ran where
  text : String
  consumed : Nat
  unfinished : Bool
  deriving DecidableEq, Repr

structure Text where
  value : String := ""
  previous : Option UInt8
  cut : Bool
  partialBytes : List UInt8 := []
  deriving DecidableEq, Repr

def Text.emit (t : Text) (ch : Char) : Text := { t with value := t.value.push ch }

def Text.resolve (t : Text) : Text :=
  let u := { t with partialBytes := [] }
  if t.partialBytes.isEmpty then u else u.emit '�'

def Text.interrupt (t : Text) : Text := { t.resolve with cut := false }

def Text.start (t : Text) (b : UInt8) : Text :=
  if t.cut then
    if b = 10 then { t with previous := some b, cut := false } else t
  else
    let u := { t with previous := some b }
    if b = 10 && t.previous == some 13 then u
    else if b = 10 ∨ b = 13 then u.emit '\n'
    else if b = 9 then u.emit '\t'
    else if b < 32 ∨ b = 127 then u
    else if b < 127 then u.emit (Char.ofNat b.toNat)
    else if 194 ≤ b ∧ b ≤ 244 then { u with partialBytes := [b] }
    else u.emit '�'

def Text.input (t : Text) (b : UInt8) : Text :=
  match t.partialBytes with
  | [] => t.start b
  | lead :: _ =>
    if !b.isUTF8ContinuationByte then t.resolve.start b
    else
      let width := if lead < 224 then 2 else if lead < 240 then 3 else 4
      let bytes := t.partialBytes ++ [b]
      if bytes.length < width then { t with partialBytes := bytes }
      else
        let c := (bytes.toByteArray.utf8DecodeChar? 0).getD '�'
        let u := { t with partialBytes := [] }
        if 128 ≤ c.toNat ∧ c.toNat < 160 then u else u.emit c

structure Point where
  text : String
  pos : Nat
  deriving DecidableEq, Repr

structure Scan where
  output : Text
  pos : Nat := 0
  vt : EscapeState := .ground
  saved : Point := ⟨"", 0⟩
  hiddenCR : Option Nat := none
  deriving DecidableEq, Repr

def Scan.openGroup (s : Scan) : Bool :=
  s.vt != .ground || !s.output.partialBytes.isEmpty || s.hiddenCR.isSome

def Scan.point (s : Scan) : Point := ⟨s.output.value, s.pos⟩

inductive Progress where
  | more (state : Scan)
  | stop (result : Point)
  deriving DecidableEq, Repr

def offer (budget : Nat) (s : Scan) : Progress :=
  if Json.textBytes s.output.value ≤ budget then .more s else .stop s.saved

def step (limit budget : Nat) (progress : Progress) (b : UInt8) : Progress :=
  match progress with
  | .stop p => .stop p
  | .more s =>
    if !s.openGroup && !s.output.cut && limit ≤ s.pos then .stop s.point
    else
      let (text, vt) := s.vt.step b
      let next := { s with pos := s.pos + 1, vt, saved := if s.openGroup then s.saved else s.point }
      if text then
        let output := s.output.input b
        let pending := if b = 13 ∧ output.cut = false ∧ vt = .ground then some next.pos else none
        let write := { next with output, hiddenCR := pending }
        match s.hiddenCR with
        | some pos =>
          if b = 10 then offer budget write
          else
            let boundary := { s.point with pos }
            if limit ≤ pos then .stop boundary else offer budget { write with saved := boundary }
        | none => offer budget write
      else if s.vt = .ground then
        let t := if s.pos = 0 then { s.output with previous := none } else s.output
        offer budget { next with output := t.interrupt }
      else if vt = .ground ∧ s.output.previous = some 13 ∧ s.hiddenCR.all (· < limit) then
        .more { next with hiddenCR := some next.pos }
      else .more next

def Point.report (p : Point) (pending : Bool) : Ran := ⟨p.text, p.pos, pending⟩

def settle (limit budget : Nat) (ended : Bool) : Progress → Ran
  | .stop p => p.report false
  | .more s =>
    if !s.openGroup then s.point.report false
    else if !ended then s.saved.report true
    else if let some pos := s.hiddenCR.filter (limit ≤ ·) then ⟨s.output.value, pos, false⟩
    else if Json.textBytes s.output.resolve.value ≤ budget then ⟨s.output.resolve.value, s.pos, false⟩
    else s.saved.report false

def initial (previous : Option UInt8) (cut : Bool) : Progress :=
  .more { output := { previous, cut } }

def run (previous : Option UInt8) (cut : Bool) (bytes : List UInt8)
    (limit budget : Nat) (ended : Bool) : Ran :=
  settle limit budget ended (bytes.foldl (step limit budget) (initial previous cut))

def reply (after start stop : Nat) (r : Ran) : Except ErrorCode Page :=
  if r.consumed = 0 ∧ !r.unfinished ∧ start < stop then .error .limitExceeded
  else
    let next := start + r.consumed
    .ok ⟨r.text, start, next, next == stop || r.unfinished, start > after⟩

def parked (after stop : Nat) : Except ErrorCode Page :=
  if stop < after then .error .invalidRequest else .ok ⟨"", stop, stop, true, after < stop⟩

def previous (bytes : List UInt8) (retained start : Nat) : Option UInt8 :=
  if start = retained then none else bytes[start - 1]?

def live (h : History) (capacity after limit budget : Nat) (ended : Bool) : Except ErrorCode Page :=
  let stop := h.bytes.length
  if stop < after then .error .invalidRequest
  else
    let retained := stop - capacity
    let start := max after retained
    let r := run (previous h.bytes retained start) (after < start)
      (h.bytes.drop start) limit budget ended
    reply after start stop r

def page (after : Nat) (requested : Option Nat) (budget : Nat)
    (source : Sum Nat (History × Nat × Bool)) : Except ErrorCode Page :=
  let limit := requested.getD tailMaxBytes
  if limit = 0 then .error .invalidRequest
  else match source with
    | .inl offset => parked after offset
    | .inr (h, capacity, ended) => live h capacity after limit budget ended

def record (previous : Option UInt8) (bytes : List UInt8) (startOffset nextOffset : Nat)
    (truncated : Bool) (budget : Nat) : Except ErrorCode Page :=
  let r := run previous false bytes bytes.length budget true
  if r.consumed = bytes.length then .ok ⟨r.text, startOffset, nextOffset, true, truncated⟩
  else .error .internal

theorem split (previous cut limit budget ended) (first second : List UInt8) :
    run previous cut (first ++ second) limit budget ended =
      settle limit budget ended (second.foldl (step limit budget)
        (first.foldl (step limit budget) (initial previous cut))) := by
  rw [run, List.foldl_append]

def Fits (budget n : Nat) : Progress → Prop
  | .stop p => Json.textBytes p.text ≤ budget ∧ p.pos ≤ n
  | .more s =>
    Json.textBytes s.output.value ≤ budget ∧ s.pos = n ∧
    Json.textBytes s.saved.text ≤ budget ∧ s.saved.pos ≤ n ∧
    (s.openGroup → s.saved.pos < n) ∧
    (∀ pos, s.hiddenCR = some pos → pos ≤ n)

private theorem offerFits {budget n} (s : Scan) (pos : s.pos = n + 1)
    (cost : Json.textBytes s.saved.text ≤ budget) (resume : s.saved.pos ≤ n)
    (cr : ∀ i, s.hiddenCR = some i → i ≤ n + 1) : Fits budget (n + 1) (offer budget s) := by
  unfold offer
  split
  · exact ⟨by assumption, pos, cost, by omega, fun _ => by omega, cr⟩
  · exact ⟨cost, by omega⟩

theorem stepFits {budget n p} (fits : Fits budget n p) (limit : Nat) (b : UInt8) :
    Fits budget (n + 1) (step limit budget p b) := by
  cases p with
  | stop pt => exact ⟨fits.1, Nat.le_succ_of_le fits.2⟩
  | more s =>
    obtain ⟨cost, pos, oldCost, oldPos, _, cr⟩ := fits
    have saved : Json.textBytes (if s.openGroup then s.saved else s.point).text ≤ budget ∧
        (if s.openGroup then s.saved else s.point).pos ≤ n := by
      split
      · exact ⟨oldCost, oldPos⟩
      · exact ⟨cost, (Nat.le_of_eq pos)⟩
    rw [step]
    split
    · exact ⟨cost, Nat.le_succ_of_le (Nat.le_of_eq pos)⟩
    dsimp only
    split
    · split
      · rename_i i hi
        split
        · exact offerFits _ (congrArg Nat.succ pos) saved.1 saved.2 (by simp [pos]; intros; omega)
        · split
          · exact ⟨cost, Nat.le_succ_of_le (cr i hi)⟩
          · exact offerFits _ (congrArg Nat.succ pos) cost (cr i hi) (by simp [pos]; intros; omega)
      · exact offerFits _ (congrArg Nat.succ pos) saved.1 saved.2 (by simp [pos]; intros; omega)
    · split
      · exact offerFits _ (congrArg Nat.succ pos) saved.1 saved.2 (fun i hi => Nat.le_succ_of_le (cr i hi))
      · split
        · exact ⟨cost, congrArg Nat.succ pos, saved.1, Nat.le_succ_of_le saved.2,
            fun _ => Nat.lt_succ_of_le saved.2, by simp [pos]⟩
        · exact ⟨cost, congrArg Nat.succ pos, saved.1, Nat.le_succ_of_le saved.2,
            fun _ => Nat.lt_succ_of_le saved.2, fun i hi => Nat.le_succ_of_le (cr i hi)⟩

theorem foldFits {budget n p} (fits : Fits budget n p) (limit) (bytes : List UInt8) :
    Fits budget (n + bytes.length) (bytes.foldl (step limit budget) p) := by
  induction bytes generalizing p n with
  | nil => exact fits
  | cons b bs ih =>
    rw [List.foldl_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (stepFits fits limit b)

def Within (budget n : Nat) (ended : Bool) (r : Ran) : Prop :=
  Json.textBytes r.text ≤ budget ∧ r.consumed ≤ n ∧
    (r.unfinished → ended = false ∧ r.consumed < n)

theorem settled {budget n p} (fits : Fits budget n p) (limit ended) :
    Within budget n ended (settle limit budget ended p) := by
  cases p with
  | stop pt => exact ⟨fits.1, fits.2, by intro h; contradiction⟩
  | more s =>
    obtain ⟨cost, pos, oldCost, oldPos, resume, cr⟩ := fits
    rw [settle]
    split
    · exact ⟨cost, Nat.le_of_eq pos, by simp [Point.report]⟩
    · rename_i pending
      split
      · exact ⟨oldCost, oldPos, fun _ => ⟨by simp_all, resume (by simpa using pending)⟩⟩
      split
      · rename_i i h
        simp only [Option.filter_eq_some_iff] at h
        exact ⟨cost, cr i h.1, by simp⟩
      · split
        · exact ⟨by assumption, Nat.le_of_eq pos, by simp⟩
        · exact ⟨oldCost, oldPos, by simp [Point.report]⟩

theorem bounds (previous cut) (bytes : List UInt8) (limit budget ended) :
    Within budget bytes.length ended (run previous cut bytes limit budget ended) := by
  have first : Fits budget 0 (initial previous cut) := by
    simp [Fits, initial, Scan.openGroup, Json.textBytes]
  simpa [run] using settled (foldFits first limit bytes) limit ended

theorem recordFits {prev xs start stop truncated budget p}
    (ok : record prev xs start stop truncated budget = .ok p) :
    Json.textBytes p.text ≤ budget ∧ p.complete ∧ p.startOffset = start ∧
      p.nextOffset = stop ∧ p.truncated = truncated := by
  dsimp only [record] at ok
  split at ok
  · cases ok
    exact ⟨(bounds prev false xs xs.length budget true).1, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem progress {h capacity after limit budget ended p}
    (ok : live h capacity after limit budget ended = .ok p) :
    Json.textBytes p.text ≤ budget ∧ p.startOffset = max after (h.bytes.length - capacity) ∧
      p.startOffset ≤ p.nextOffset ∧ p.nextOffset ≤ h.bytes.length ∧
      (p.complete = false → p.startOffset < p.nextOffset ∧ p.nextOffset < h.bytes.length) ∧
      (ended → p.complete → p.nextOffset = h.bytes.length) := by
  dsimp only [live] at ok
  split at ok
  · contradiction
  · let start := max after (h.bytes.length - capacity)
    let r := run (previous h.bytes (h.bytes.length - capacity) start) (after < start)
      (h.bytes.drop start) limit budget ended
    change reply after start h.bytes.length r = .ok p at ok
    have result : Within budget (h.bytes.drop start).length ended r := bounds ..
    obtain ⟨cost, size, pending⟩ := result
    rw [List.length_drop] at size pending
    have inRange : start ≤ h.bytes.length := by unfold start; omega
    unfold reply at ok
    split at ok
    · contradiction
    · cases ok
      refine ⟨cost, rfl, Nat.le_add_right .., by dsimp; omega, ?_, ?_⟩
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        rintro ⟨ne, done⟩
        simp_all only [Bool.not_false, true_and]
        omega
      · simp only [Bool.or_eq_true, beq_iff_eq]
        rintro final (eq | wait)
        · exact eq
        · have := (pending wait).1
          simp_all

theorem pending :
    run none false [27,91,13,109] 1 2 false = ⟨"", 0, true⟩ ∧
    run none false [27,91,13,109,10] 1 2 false = ⟨"\n", 5, false⟩ ∧
    run none false [27,91,13,109] 1 2 true = ⟨"\n", 4, false⟩ := by decide +kernel

theorem partialCharacter :
    run none false [65,195] 2 4 false = ⟨"A", 1, true⟩ ∧
    run none false [65,195] 2 4 true = ⟨"A�", 2, false⟩ ∧
    run none false [195,27,91,109,169] 5 6 true = ⟨"��", 5, false⟩ ∧
    run none false [224,128,128] 3 3 true = ⟨"�", 3, false⟩ := by decide +kernel

theorem oversized :
    page 0 none 1 (.inr (⟨[34], []⟩, 1, false)) = .error .limitExceeded ∧
    page 0 none 2 (.inr (⟨[34], []⟩, 1, false)) = .ok ⟨"\"",0,1,true,false⟩ := by
  exact ⟨rfl, rfl⟩

theorem partialLine :
    run none true [65,10,66] 1 3 false = ⟨"", 2, false⟩ ∧
    run none true [65,27,91,109,66] 5 3 false = ⟨"B", 5, false⟩ := by decide +kernel

theorem cutResume :
    live ⟨[88,65,66,67,13,27,91], []⟩ 6 0 9 2 false = .ok ⟨"",1,5,true,true⟩ ∧
    live ⟨[88,65,66,67,13,27,91,75,10], []⟩ 6 5 9 2 false = .ok ⟨"\n",5,9,true,false⟩ ∧
    live ⟨[88,65,66,67,13,27,91,75,10], []⟩ 6 0 9 2 false = .ok ⟨"\n",3,9,true,true⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem literalReadings :
    let damaged : List UInt8 := [224,128,128]
    let replaced := (run none false damaged 17 16 false).text
    let escaped := (run none false [97,27,93,120,120,27,91,48,109,98,7,99] 17 16 false).text
    replaced = "�" ∧ replaced ≠ String.ofList (damaged.map fun _ => '�') ∧
      escaped = "abc" ∧ escaped ≠ "ac" := by decide +kernel

theorem groupedCRLF :
    let before : History := ⟨[13,10], []⟩
    let later := before.write [65]
    let read := fun h after => (live h 2 after 1 2 false).toOption
    let pages := do
      let a ← read before 0
      let b ← read later a.nextOffset
      pure (a, b)
    pages = some (⟨"\n",0,2,true,false⟩, ⟨"A",2,3,true,false⟩) := by rfl

theorem stableOnResume :
    let before : History := ⟨[88,65,66,67,13,27,91], []⟩
    let later := before.write [75,10]
    let read := fun h start => (live h 6 start 9 8 false).toOption
    let resumed := fun start => do
      let a ← read before start
      let b ← read later a.nextOffset
      pure (a.text ++ b.text)
    resumed 0 = (read later 0).map Page.text ∧ resumed 1 = some "ABC\n" := by
  exact ⟨rfl, rfl⟩

theorem trailingCR :
    run none false [13,13,13] 3 6 false = ⟨"\n\n", 2, true⟩ ∧
    run none false [13] 1 2 false = ⟨"", 0, true⟩ ∧
    run none false [13] 1 2 true = ⟨"\n", 1, false⟩ ∧
    run none false [13,13,10] 3 2 false = ⟨"\n", 1, false⟩ := by decide +kernel

end V2.Tail

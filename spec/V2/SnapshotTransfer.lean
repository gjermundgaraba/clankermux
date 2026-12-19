import V2.Stream
import V2.Errors

namespace V2.SnapshotTransfer

def headerAt (bytes : List UInt8) (pos : Nat) : Option (Nat × Nat) :=
  match bytes.drop pos with
  | a :: b :: c :: d :: e :: f :: _ :: _ :: _ :: _ :: _ =>
    some ((b.toBitVec ++ a.toBitVec).toNat,
      (f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec).toNat)
  | _ => none

def scanReady (bytes : List UInt8) (pos : Nat) : Option Nat :=
  if pos + 10 ≤ bytes.length then
    match headerAt bytes pos with
    | none => none
    | some (tag, len) =>
      let next := pos + 10 + len
      if next ≤ bytes.length then
        if tag = 5 then some next else scanReady bytes next
      else none
  else none
termination_by bytes.length - pos
decreasing_by omega

def readyEnd (bytes : List UInt8) : Option Nat := scanReady bytes 10

theorem scanBounds {bytes pos stop} (h : scanReady bytes pos = some stop) :
    pos + 10 ≤ stop ∧ stop ≤ bytes.length := by
  rw [scanReady] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h
  · cases h; omega
  · have := scanBounds h
    omega
termination_by bytes.length - pos
decreasing_by omega

structure Image where
  cut : Cursor
  bytes : List UInt8
  ready : Nat
  deriving Repr

inductive Frame where
  | attached (cut : Cursor) (snapshotBytes : Nat)
  | snapshot (bytes : List UInt8)
  | ready
  | done
  | stream (event : StreamEvent)
  deriving DecidableEq, Repr

def Frame.payload : Frame → List UInt8
  | .snapshot xs => xs
  | _ => []

def Started (i : Image) (limit : Nat) (frames : List Frame) : Prop :=
  readyEnd i.bytes = some i.ready ∧
    ∃ chunks : List (List UInt8), chunks.flatten = i.bytes.take i.ready ∧
      (∀ c ∈ chunks, 0 < c.length ∧ c.length ≤ limit) ∧
      frames = .attached i.cut i.bytes.length :: chunks.map Frame.snapshot ++ [.ready]

inductive During (i : Image) (limit : Nat) : Nat → List Frame → Nat → Prop where
  | pause {pos} : During i limit pos [] pos
  | live {pos rest stop} (event : StreamEvent) (tail : During i limit pos rest stop) :
      During i limit pos (.stream event :: rest) stop
  | chunk {pos next rest stop} (data : List UInt8)
      (split : i.bytes.drop pos = data ++ i.bytes.drop next)
      (span : next = pos + data.length) (bound : next ≤ i.bytes.length)
      (size : data.length ≤ limit) (progress : pos < next ∨ next = i.bytes.length)
      (tail : During i limit next rest stop) :
      During i limit pos (.snapshot data :: rest) stop

def Complete (i : Image) (limit : Nat) (frames : List Frame) : Prop :=
  ∃ front rest, Started i limit front ∧ During i limit i.ready rest i.bytes.length ∧
    frames = front ++ rest ++ [.done]

theorem Started.frontier {i limit frames} (h : Started i limit frames) :
    frames.flatMap Frame.payload = i.bytes.take i.ready ∧
    frames.getLast? = some .ready ∧
    ∀ e, Frame.stream e ∉ frames := by
  obtain ⟨_, chunks, bytes, _, rfl⟩ := h
  simp [Frame.payload, List.flatMap_map, bytes]
  exact List.getLast?_concat (l := Frame.attached i.cut i.bytes.length :: chunks.map Frame.snapshot)

theorem During.conserves {i limit pos frames stop} (h : During i limit pos frames stop) :
    i.bytes.drop pos = frames.flatMap Frame.payload ++ i.bytes.drop stop ∧
    Frame.done ∉ frames ∧ Frame.ready ∉ frames := by
  induction h with
  | pause => simp
  | live _ _ ih => simpa [Frame.payload] using ih
  | chunk data split _ _ _ _ _ ih =>
    simp only [List.flatMap_cons, Frame.payload, List.append_assoc, ← ih.1]
    exact ⟨split, by simp [ih.2]⟩

theorem Complete.conserves {i limit frames} (h : Complete i limit frames) :
    frames.flatMap Frame.payload = i.bytes ∧
    frames.filter (· == Frame.ready) = [.ready] ∧
    frames.filter (· == Frame.done) = [.done] := by
  obtain ⟨front, rest, start, during, rfl⟩ := h
  have bytes := start.frontier.1
  obtain ⟨suffix, unfinished, past⟩ := during.conserves
  simp only [List.drop_length, List.append_nil] at suffix
  refine ⟨by simp [Frame.payload, bytes, ← suffix], ?_⟩
  obtain ⟨_, chunks, _, _, rfl⟩ := start
  have clean (f : Frame) {xs : List Frame} (absent : f ∉ xs) :
      xs.filter (· == f) = [] := List.filter_eq_nil_iff.mpr (by simp; grind)
  simp [clean _ unfinished, clean _ past,
    clean .ready (show Frame.ready ∉ chunks.map Frame.snapshot by simp),
    clean .done (show Frame.done ∉ chunks.map Frame.snapshot by simp)]

def InFlight (i : Image) (limit : Nat) (frames : List Frame) (pos : Nat) : Prop :=
  ∃ front rest, Started i limit front ∧ During i limit i.ready rest pos ∧
    frames = front ++ rest

theorem InFlight.interrupt {i limit frames pos} (active : InFlight i limit frames pos) :
    frames.flatMap Frame.payload ++ i.bytes.drop pos = i.bytes ∧ Frame.done ∉ frames := by
  obtain ⟨_, _, front, tail, rfl⟩ := active
  obtain ⟨suffix, unfinished, _⟩ := tail.conserves
  constructor
  · rw [List.flatMap_append, front.frontier.1, List.append_assoc, ← suffix, List.take_append_drop]
  · obtain ⟨_, _, _, _, rfl⟩ := front
    simp [unfinished]

private theorem During.prefix {i limit pos frames stop observed}
    (h : During i limit pos frames stop) (seen : List.IsPrefix observed frames) :
    ∃ next, During i limit pos observed next := by
  induction h generalizing observed with
  | pause => simp at seen; subst observed; exact ⟨_, .pause⟩
  | live event _ ih =>
    rcases List.prefix_cons_iff.mp seen with rfl | ⟨_, rfl, sub⟩
    · exact ⟨_, .pause⟩
    obtain ⟨next, tail⟩ := ih sub
    exact ⟨next, .live event tail⟩
  | chunk data split span bound size progress _ ih =>
    rcases List.prefix_cons_iff.mp seen with rfl | ⟨_, rfl, sub⟩
    · exact ⟨_, .pause⟩
    obtain ⟨next, tail⟩ := ih sub
    exact ⟨next, .chunk data split span bound size progress tail⟩

theorem Complete.interrupt {i limit frames observed}
    (h : Complete i limit frames) (seen : List.IsPrefix observed frames)
    (beforeEnd : Frame.done ∉ observed) :
    List.IsPrefix (observed.flatMap Frame.payload) i.bytes ∧
      ((Frame.ready ∉ observed ∧ ∀ e, Frame.stream e ∉ observed) ∨
        ∃ pos, InFlight i limit observed pos) := by
  constructor
  · obtain ⟨rest, split⟩ := seen
    exact ⟨rest.flatMap Frame.payload, by rw [← List.flatMap_append, split, h.conserves.1]⟩
  obtain ⟨front, rest, start, history, rfl⟩ := h
  have proper {xs ys : List Frame} {f : Frame} (pre : List.IsPrefix xs (ys ++ [f]))
      (short : ¬List.IsPrefix (ys ++ [f]) xs) : List.IsPrefix xs ys := by
    refine List.prefix_of_prefix_length_le pre (List.prefix_append ys [f]) ?_
    have lt : xs.length ≠ (ys ++ [f]).length := fun eq =>
      short (by rw [pre.eq_of_length eq]; exact List.prefix_rfl)
    have le := pre.length_le
    simp at le lt
    omega
  have before := proper seen (fun sub => beforeEnd (sub.subset (by simp)))
  by_cases covers : List.IsPrefix front observed
  · obtain ⟨tail, rfl⟩ := covers
    obtain ⟨pos, valid⟩ := history.prefix ((List.prefix_append_right_inj _).mp before)
    exact .inr ⟨pos, _, _, start, valid, rfl⟩
  · have pre := (List.prefix_or_prefix_of_prefix before (List.prefix_append front rest)).resolve_right covers
    obtain ⟨_, chunks, _, _, rfl⟩ := start
    let body := Frame.attached i.cut i.bytes.length :: chunks.map Frame.snapshot
    have small : List.IsPrefix observed body := proper pre covers
    exact .inl ⟨fun mem => (by simpa [body] using small.subset mem),
      fun e mem => (by simpa [body] using small.subset mem)⟩

namespace Server

def boundary (bytes : List UInt8) : Except ErrorCode Nat :=
  match readyEnd bytes with
  | some n => .ok n
  | none => .error .internal

def lastOutput (previous : Option Nat) (now consumed : Nat) : Option Nat :=
  if consumed = 0 then previous else some now

def historyDue (liveBytes : Nat) : Bool := liveBytes ≥ 65536

def burstDeadline (last : Option Nat) (now start stop : Nat) (marker : Bool)
    (input : Option Nat) : Option Nat := do
  let t ← last
  let urgent := marker || input.any (fun p => start ≤ p && p < stop)
  if 0 < stop - start ∧ stop - start < 65536 ∧ ¬urgent ∧ now < t + 1000000 then
    some (t + 1000000)
  else none

end Server
end V2.SnapshotTransfer

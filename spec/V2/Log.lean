import V2.Stream
import V2.Errors
import V2.Limits

namespace V2.Log

structure Completion where
  exit : Exit
  offset : Nat
  incomplete : Bool
  unsaved : Bool
  deriving DecidableEq, Repr

structure Progress where
  exit : Option Exit
  data : List UInt8
  startOffset : Nat
  nextOffset : Nat
  incomplete : Bool
  unsaved : Bool
  deriving DecidableEq, Repr

structure Window where
  previous : Option UInt8
  bytes : List UInt8
  startOffset : Nat
  nextOffset : Nat
  truncated : Bool
  deriving DecidableEq, Repr

inductive File where
  | unavailable
  | statFailed
  | opened (length : Nat) (contents : Option (List UInt8))
  deriving DecidableEq, Repr

def validLimit (limit : Nat) : Prop := 1 ≤ limit ∧ limit ≤ tailMaxBytes

instance (limit : Nat) : Decidable (validLimit limit) := by unfold validLimit; infer_instance

def first (after stop limit : Nat) : Nat := stop - min (stop - after) limit

def read (contents : Option (List UInt8)) (start stop : Nat) : Option (List UInt8) :=
  if start = stop then some []
  else contents.bind fun bytes =>
    if stop ≤ bytes.length then some ((bytes.take stop).drop start) else none

def completed (marker : Except ErrorCode Completion) (file : File) : Except ErrorCode Completion := do
  let c ← marker
  match file with
  | .opened len _ => if !c.incomplete && len == c.offset then return c else throw .internal
  | _ => throw .internal

def window (contents : Option (List UInt8)) (after stop limit : Nat) : Except ErrorCode Window := do
  if after > stop then throw .invalidRequest
  let start := first after stop limit
  let some bytes := read contents (start - 1) stop | throw .internal
  let context := if start = 0 then 0 else 1
  return ⟨(bytes.take context).head?, bytes.drop context, start, stop, decide (after < start)⟩

def record (marker : Except ErrorCode Completion) (file : File) (after : Nat)
    (maxBytes : Option Nat) : Except ErrorCode (Exit × Window) := do
  let limit := maxBytes.getD tailMaxBytes
  if ¬validLimit limit then throw .invalidRequest
  let c ← completed marker file
  let .opened _ contents := file | throw .internal
  return (c.exit, ← window contents after c.offset limit)

structure FilterInput where
  previous : Option UInt8
  bytes : List UInt8
  skipPartial : Bool
  maxBytes : Nat
  budget : Nat
  final : Bool
  deriving DecidableEq, Repr

def Window.input (w : Window) (budget : Nat) : FilterInput :=
  ⟨w.previous, w.bytes, false, w.bytes.length, budget, true⟩

def finishRecord (selection : Except ErrorCode (Exit × Window)) (consumed : Nat) :
    Except ErrorCode (Exit × Window) :=
  selection.bind fun result =>
    if consumed = result.2.bytes.length then .ok result else .error .internal

theorem fullWindow (e : Exit) (w : Window) (consumed : Nat) :
    finishRecord (.ok (e, w)) consumed = .ok (e, w) ↔ consumed = w.bytes.length := by
  simp [finishRecord, Except.bind]

def lost (c : Option Completion) (after : Nat) : Progress :=
  ⟨c.map (·.exit), [], after, after, true, c.any (·.unsaved)⟩

def progress (c : Option Completion) (file : File) (after limit : Nat) :
    Except ErrorCode Progress :=
  match file with
  | .unavailable => .ok (lost c after)
  | .statFailed => .error .internal
  | .opened len contents =>
    let stop := (c.map (·.offset)).getD len
    let start := first after stop limit
    if after > stop then .error .invalidRequest
    else if len ≠ stop then .ok (lost c after)
    else match read contents start stop with
      | none => .ok (lost c after)
      | some bytes =>
        .ok ⟨c.map (·.exit), bytes, start, stop, c.any (·.incomplete), c.any (·.unsaved)⟩

structure Watch where
  closed : Bool
  result : Option Completion
  deriving DecidableEq, Repr

def select : Option (Except ErrorCode Completion) → Option Watch → Except ErrorCode (Option Completion)
  | none, _ => .error .noSuchSession
  | some marker, none => marker.map some
  | some _, some ⟨true, none⟩ => .error .internal
  | some _, some w => .ok w.result

theorem known (marker : Except ErrorCode Completion) (closed : Bool) (c : Completion) :
    select (some marker) (some ⟨closed, some c⟩) = .ok (some c) := by
  cases closed <;> rfl

def follow (directory : Option (Except ErrorCode Completion)) (live : Option Watch) (file : File)
    (after : Nat) (maxBytes timeoutMs : Option Nat) : Except ErrorCode Progress :=
  let limit := maxBytes.getD tailMaxBytes
  if validLimit limit ∧ timeoutMs.getD 0 ≤ 300000 then
    (select directory live).bind fun c => progress c file after limit
  else .error .invalidRequest

theorem interval {after stop : Nat} (h : after ≤ stop) (limit : Nat) :
    after ≤ first after stop limit ∧
    first after stop limit + min (stop - after) limit = stop ∧
    (after < first after stop limit ↔ limit < stop - after) := by
  unfold first
  omega

theorem readable (bytes : List UInt8) {start stop : Nat}
    (available : stop ≤ bytes.length) :
    read (some bytes) start stop = some ((bytes.take stop).drop start) := by
  by_cases h : start = stop
  · simp [read, h]
  · simp [read, h, available]

theorem suffix (bytes : List UInt8) (c : Option Completion) {after stop : Nat}
    (h : after ≤ stop) (available : stop ≤ bytes.length)
    (current : (c.map (·.offset)).getD stop = stop) (limit : Nat) :
    let start := first after stop limit
    let data := (bytes.take stop).drop start
    progress c (.opened stop (some bytes)) after limit =
      .ok ⟨c.map (·.exit), data, start, stop, c.any (·.incomplete), c.any (·.unsaved)⟩ ∧
    data.length = min (stop - after) limit := by
  have pos := interval h limit
  simp [progress, current, Nat.not_lt.mpr h, readable bytes available,
    Nat.min_eq_left available]
  omega

theorem noAdvance (c : Completion) {after : Nat} (h : after < c.offset)
    {limit : Nat} (room : 0 < limit) :
    progress (some c) (.opened c.offset none) after limit =
      .ok ⟨some c.exit, [], after, after, true, c.unsaved⟩ := by
  have ne : first after c.offset limit ≠ c.offset := by unfold first; omega
  simp [progress, read, ne, lost, Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem incompleteRecord (c : Completion) (damage : c.incomplete = true) (f : File) :
    completed (.ok c) f = .error .internal := by
  cases f <;> simp [completed, damage, Bind.bind, Except.bind] <;> rfl

theorem previousByte (bytes : List UInt8) {after stop limit : Nat}
    (h : after ≤ stop) (available : stop ≤ bytes.length) :
    let start := first after stop limit
    window (some bytes) after stop limit = .ok
      ⟨if start = 0 then none else bytes[start - 1]?, (bytes.take stop).drop start,
        start, stop, decide (after < start)⟩ := by
  have pos := interval h limit
  simp [window, Nat.not_lt.mpr h, readable bytes available]
  split
  · simp_all; rfl
  · rename_i nz
    have one : first after stop limit - 1 + 1 = first after stop limit := by omega
    have lt : first after stop limit - 1 < stop := by omega
    have head (bs : List UInt8) : (bs.take 1).head? = bs.head? := by cases bs <;> rfl
    simp [one, head, List.head?_drop, lt]
    rfl

theorem readBoth (bytes : List UInt8) (c : Completion) (len : c.offset = bytes.length)
    (intact : c.incomplete = false) {after limit : Nat} (inRange : after ≤ c.offset)
    (valid : validLimit limit) :
    let f := File.opened c.offset (some bytes)
    ∃ p w, follow (some (.ok c)) none f after (some limit) none = .ok p ∧
      record (.ok c) f after (some limit) = .ok (c.exit, w) ∧
      p.data = w.bytes ∧ p.startOffset = w.startOffset ∧ p.nextOffset = w.nextOffset ∧
      p.exit = some c.exit ∧ p.data.length = min (c.offset - after) limit := by
  have available : c.offset ≤ bytes.length := Nat.le_of_eq len
  obtain ⟨delivered, size⟩ := suffix bytes (some c) inRange available rfl limit
  have selected := previousByte (limit := limit) bytes inRange available
  simp only [follow, select, Except.map, record, Option.getD, valid, not_true_eq_false, completed,
    intact, Bind.bind, Except.bind, Except.pure, Bool.not_false, beq_self_eq_true,
    Bool.and_self, pure, ite_true, ite_false, true_and, selected]
  exact ⟨_, _, delivered, rfl, rfl, rfl, rfl, rfl, size⟩

theorem noResult (marker : Except ErrorCode Completion) :
    select (some marker) (some ⟨true, none⟩) = .error .internal := rfl

theorem invalidFirst (directory : Option (Except ErrorCode Completion)) (live : Option Watch)
    (file : File) (after : Nat) (limit timeout : Option Nat)
    (bad : ¬validLimit (limit.getD tailMaxBytes) ∨ 300000 < timeout.getD 0) :
    follow directory live file after limit timeout = .error .invalidRequest := by
  have reject : ¬(validLimit (limit.getD tailMaxBytes) ∧ timeout.getD 0 ≤ 300000) := by
    rintro ⟨legal, timely⟩
    exact bad.elim (· legal) (Nat.not_lt.mpr timely)
  simp [follow, reject]

theorem zeroBytes (c : Completion) (limit : Nat) :
    progress (some c) (.opened c.offset none) c.offset limit =
      .ok ⟨some c.exit, [], c.offset, c.offset, c.incomplete, c.unsaved⟩ := by
  simp [progress, read, first]

theorem unsavedSignal :
    let c : Completion := ⟨.signal "TERM", 4, false, true⟩
    let saved := some (.error .noSuchSession : Except ErrorCode Completion)
    let f := File.opened 4 (some [65, 13, 10, 255])
    follow saved (some ⟨true, some c⟩) f 1 (some 2) none =
      .ok ⟨some c.exit, [10, 255], 2, 4, false, true⟩ ∧
    follow saved none f 1 (some 2) none = .error .noSuchSession := by
  exact ⟨rfl, rfl⟩

end V2.Log

import V2.Stream
import V2.Errors
import V2.Status

namespace V2.Wait

structure OutputCondition where
  text : Option String := none
  regex : Option String := none
  deriving DecidableEq, Repr

structure StatusCondition where
  states : List ProgramState
  record : Option String := none
  deriving DecidableEq, Repr

structure Until where
  exited : Option Bool := none
  output : Option OutputCondition := none
  status : Option StatusCondition := none
  prompt : Option Bool := none
  quietMs : Option Nat := none
  deriving DecidableEq, Repr

inductive Needle where
  | literal (bytes : List UInt8)
  | regex (pattern : String)
  deriving DecidableEq, Repr

structure Facts where
  exited : Bool
  output : Option Needle
  status : Option StatusCondition
  prompt : Bool
  quietMs : Option Nat
  deriving DecidableEq, Repr

def validate (compileOk : String → Bool) (u : Until) : Except ErrorCode Facts := do
  let output ← match u.output with
    | none => pure none
    | some ⟨some text, none⟩ =>
      if text.isEmpty then throw .invalidRequest
      else pure (some (Needle.literal text.toUTF8.data.toList))
    | some ⟨none, some re⟩ =>
      if compileOk re then pure (some (Needle.regex re)) else throw .invalidRequest
    | some _ => throw .invalidRequest
  if u.status.any (fun s => s.states.isEmpty) || u.exited == some false || u.prompt == some false then
    throw .invalidRequest
  if u.exited.isNone && output.isNone && u.status.isNone && u.prompt.isNone && u.quietMs.isNone then
    throw .invalidRequest
  return ⟨u.exited.isSome, output, u.status, u.prompt.isSome, u.quietMs⟩

def anchor (current : Cursor) (requested : Option Cursor) : Except ErrorCode Cursor :=
  let c := requested.getD current
  if c.offset ≤ current.offset ∧ c.marker ≤ current.marker then .ok c
  else .error .invalidRequest

structure Arm where
  facts : Facts
  after : Cursor
  statusSince : Nat
  startedNs : Nat
  deriving DecidableEq, Repr

def arm (facts : Facts) (after : Cursor) (nowNs : Nat) : Arm :=
  ⟨facts, after, 0, nowNs⟩

def forSend (facts : Facts) (current : Cursor) (tick nowNs : Nat) : Arm :=
  ⟨facts, current, tick, nowNs⟩

def status (w : Arm) (records : List Reported) : Option StatusRecord := do
  let condition ← w.facts.status
  let r ← records.find? fun r =>
    w.statusSince < r.tick && condition.states.contains r.record.state &&
      condition.record.all (· == r.record.id)
  return r.record

theorem anchorBound (current : Cursor) (requested : Option Cursor) (c : Cursor) :
    anchor current requested = .ok c ↔
      c = requested.getD current ∧ c.offset ≤ current.offset ∧ c.marker ≤ current.marker := by
  simp only [anchor]
  split <;> simp_all <;> grind

theorem sendFresh {facts current tick nowNs records record}
    (held : status (forSend facts current tick nowNs) records = some record) :
    ∃ r ∈ records, r.record = record ∧ tick < r.tick := by
  unfold status at held
  cases h : facts.status with
  | none => simp [forSend, h] at held
  | some condition =>
    simp only [forSend, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at held
    generalize lookup : List.find? _ records = found at held
    cases found with
    | none => contradiction
    | some report =>
      exact ⟨report, List.mem_of_find?_eq_some lookup, Option.some.inj held,
        by have ok := List.find?_some lookup; simp at ok; exact of_decide_eq_true ok.1.1⟩

end V2.Wait

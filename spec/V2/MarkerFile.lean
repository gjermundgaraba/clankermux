import V2.Log

namespace V2.MarkerFile

structure Stored where
  exit : Exit
  offset : Nat
  incomplete : Bool
  deriving DecidableEq, Repr

def store (c : Log.Completion) : Stored := ⟨c.exit, c.offset, c.incomplete⟩

def restore (s : Stored) : Log.Completion := ⟨s.exit, s.offset, s.incomplete, false⟩

inductive Fault where
  | notFound
  | other
  deriving DecidableEq, Repr

structure Input where
  bytes : List UInt8
  readError : Bool

structure Handle where
  regular : Except Fault Bool
  input : Input

def checked (opened : Except Fault Handle) : Except Fault Input := do
  let file ← opened
  if ← file.regular then return file.input
  throw .other

def decode (limit : Nat) (parse : List UInt8 → Option Stored) (input : Input) : Except ErrorCode Log.Completion := do
  if input.readError && input.bytes.length < limit then throw .internal
  let some s := parse (input.bytes.take limit) | throw .internal
  return restore s

def lookup (limit idBytes : Nat) (uuid : Bool) (opened : Except Fault Handle)
    (parse : List UInt8 → Option Stored) : Except ErrorCode Log.Completion :=
  if uuid && idBytes == 36 then
    match checked opened with
    | .error .notFound => .error .noSuchSession
    | .error .other => .error .internal
    | .ok input => decode limit parse input
  else .error .noSuchSession

inductive Publication where
  | noTemp
  | writeFailed (value : Stored)
  | refused (value : Stored)
  | published (value : Stored)
  deriving DecidableEq, Repr

def publish (c : Log.Completion) (prepared written linked : Bool) : Publication :=
  if !prepared then .noTemp
  else if !written then .writeFailed (store c)
  else if !linked then .refused (store c)
  else .published (store c)

theorem persisted (c : Log.Completion) :
    restore (store c) = { c with unsaved := false } := rfl

theorem publication (c : Log.Completion) (prepared written linked : Bool) (value : Stored) :
    publish c prepared written linked = .published value ↔
      prepared ∧ written ∧ linked ∧ store c = value := by
  cases prepared <;> cases written <;> cases linked <;> simp [publish]

theorem recovered (limit : Nat) (c : Log.Completion) (input : Input) (parse : List UInt8 → Option Stored)
    (complete : input.readError = false ∨ limit ≤ input.bytes.length)
    (parsed : parse (input.bytes.take limit) = some (store c)) :
    lookup limit 36 true (.ok ⟨.ok true, input⟩) parse = .ok { c with unsaved := false } := by
  change decode limit parse input = _
  have clean : ¬(input.readError ∧ input.bytes.length < limit) := by
    rintro ⟨error, short⟩
    exact complete.elim (by simp [error]) (Nat.not_le.mpr short)
  simp [decode, clean, parsed, persisted, Pure.pure, Except.pure]

end V2.MarkerFile

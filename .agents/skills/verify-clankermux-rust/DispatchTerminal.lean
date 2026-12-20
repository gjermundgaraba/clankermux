import DispatchEntry
import BudgetTraffic

open Aeneas Aeneas.Std Result WriterProof
open V2.Dispatch

namespace Operation

variable {T : Type}

def image (serialize : T → V2.Json) (id : Int) : Except Failure T → V2.Json
  | .ok v => V2.Payload.replyObject id (serialize v)
  | .error e => V2.Payload.errorObject (some id) e.code e.message

def kind : Except Failure T → V2.FrameKind
  | .ok _ => .reply
  | .error _ => .error

def diagnostic (id : Int) : Except Failure T → V2.Json
  | .ok _ => Budget.oversizeError id
  | .error e => V2.Payload.errorObject (some id) e.code e.message

def disposition (limit : Nat) (encode : T → V2.Json) (id : Int) (result : Except Failure T) :=
  V2.Dispatch.offer id limit (image encode id result).bytes (diagnostic id result).bytes result

def write (w : gate.Writer) (id : Std.I64) : Delivery T → Result (Budget.Attempt T)
  | .Ok value => gate.Writer.impl.reply w id value
  | .Err e => do
    let err ← w.reject id e
    ok (.Err err)

def packet (id : Std.I64) (result : Except Failure T) : Budget.Attempt T → Prop
  | .Ok (.Reply, ch, body) => ch = 0#u32 ∧ body.id = id ∧ result = .ok body.result
  | .Err (false, .Error, ch, err) => ch = 0#u32 ∧ err.id = some id ∧
    ∃ origin, result = .error ⟨origin, Admission.error err.code, err.message⟩
  | _ => False

structure Frames where
  reply : Frame
  error : Frame
  fallback : Frame

def Frames.writer (frames : Frames) (limit : Std.Usize) : gate.Writer :=
  ⟨limit, frames.reply.slice, frames.error.slice⟩

def Frames.final (frames : Frames) (limit : Nat) (encode : T → V2.Json)
    (id : Int) (r : Except Failure T) :=
  if r.isOk then Budget.outgoing limit id (image encode id r) frames.reply frames.error frames.fallback
  else if (diagnostic id r).bytes ≤ limit then frames.error else frames.fallback

structure Encodings (frames : Frames) (limit : Nat) (encode : T → V2.Json)
    (id : Int) (r : Except Failure T) : Prop where
  reply : r.isOk → Budget.frame .reply (image encode id r) (bytes frames.reply)
  error : (¬r.isOk ∨ limit < (image encode id r).bytes) →
    Budget.frame .error (diagnostic id r) (bytes frames.error)
  fallback : (¬r.isOk ∨ limit < (image encode id r).bytes) → limit < (diagnostic id r).bytes →
    Budget.frame .error (image encode id (disposition limit encode id r).2) (bytes frames.fallback)

theorem select (limit : Std.Usize) (id : Std.I64) (source : Origin) (out : Delivery T)
    (encode : T → V2.Json) (frames : Frames)
    (supplied : Encodings frames limit.val encode id.val (report source out)) :
    let r := report source out
    let final := (disposition limit.val encode id.val r).2
    let f := frames.final limit.val encode id.val r
    ∃ actual, write (frames.writer limit) id out = ok actual ∧ packet id final actual ∧
      Budget.frame (kind final) (image encode id.val final) (bytes f) := by
  intro r final f
  cases out with
  | Err e =>
    have fail : ¬r.isOk := by simp [r, report, Except.isOk, Except.toBool]
    have raw := supplied.error (.inl fail)
    have full := Budget.encodedFrame _ _ _ raw
    rw [write, (Budget.contexts (frames.writer limit) 0#u32 id e.1 e.2 full).2.1, bind_ok]
    refine ⟨_, rfl, ⟨rfl, rfl, source, rfl⟩, ?_⟩
    by_cases size : (diagnostic id.val r).bytes ≤ limit.val
    · rw [show f = frames.error by simp [f, Frames.final, fail, size]]
      have detail : Budget.details (frames.writer limit) (diagnostic id.val r).bytes e.2 = e.2 := ite_eq_left size
      change Budget.frame .error (V2.Payload.errorObject (some id.val) (Admission.error e.1)
        (Budget.details (frames.writer limit) (diagnostic id.val r).bytes e.2)) _
      rw [detail]
      exact raw
    · rw [show f = frames.fallback by simp [f, Frames.final, fail, size]]
      exact supplied.fallback (.inl fail) (Nat.lt_of_not_ge size)
  | Ok v =>
    have yes : r.isOk := rfl
    have raw : Budget.frame .reply (image encode id.val r) (bytes frames.reply) := supplied.reply yes
    have encoded := Budget.encodedFrame _ _ _ raw
    have error : limit.val < (image encode id.val r).bytes →
        Budget.Encoded frames.error.slice (diagnostic id.val r).bytes :=
      fun over => Budget.encodedFrame _ _ _ (supplied.error (.inr over))
    rw [write, Budget.reply (frames.writer limit) id v encoded error]
    rw [show (frames.writer limit).max_frame = limit from rfl]
    by_cases size : (image encode id.val r).bytes ≤ limit.val
    · rw [ite_eq_left size]
      have choice : final = .ok v := by
        unfold final disposition V2.Dispatch.offer; simp [V2.Writing.reply, size]; rfl
      rw [choice, show f = frames.reply by simp [f, Frames.final, yes, Budget.outgoing, size]]
      exact ⟨_, rfl, ⟨rfl,rfl,rfl⟩, raw⟩
    · rw [ite_eq_right size]
      have over := Nat.lt_of_not_ge size
      have choice : final = .error ⟨.replacement, .limitExceeded,
          Budget.details (frames.writer limit) (diagnostic id.val r).bytes "reply exceeds max_frame"⟩ := by
        unfold final disposition V2.Dispatch.offer; simp [V2.Writing.reply, size]; rfl
      refine ⟨_, rfl, ⟨rfl,rfl,.replacement,choice⟩, ?_⟩
      have observed : Budget.oversizeError id.val = diagnostic id.val r := rfl
      by_cases cap : (diagnostic id.val r).bytes ≤ limit.val
      · rw [choice, show f = frames.error by simp [f, Frames.final, yes, Budget.outgoing, size, observed, cap]]
        have detail : Budget.details (frames.writer limit) (diagnostic id.val r).bytes "reply exceeds max_frame" =
            "reply exceeds max_frame" := ite_eq_left cap
        rw [detail]
        exact supplied.error (.inr over)
      · rw [show f = frames.fallback by simp [f, Frames.final, yes, Budget.outgoing, size, observed, cap]]
        have tag : kind final = .error := by rw [choice];rfl
        rw [tag]
        exact supplied.fallback (.inr over) (Nat.lt_of_not_ge cap)

end Operation

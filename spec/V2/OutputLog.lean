import V2.MarkerFile
import V2.Drain

namespace V2.OutputLog

def completion (e : End) (exit : Exit) : Log.Completion :=
  ⟨exit, e.raw.length, e.incomplete, false⟩

inductive Handoff (α : Type) where
  | publish (id : α) (value : Log.Completion) (result : MarkerFile.Publication)
  | send (value : Option Log.Completion)
  | ended (handle : Nat) (exit : Exit)
  | retire (id : α)
  deriving DecidableEq, Repr

def delivered (c : Log.Completion) (result : MarkerFile.Publication) : Log.Completion :=
  match result with
  | .published _ => c
  | _ => { c with unsaved := true }

def managed {α : Type} (id : α) (terminal : Option Nat) (e : End) (exit : Exit)
    (result : MarkerFile.Publication) : List (Handoff α) :=
  let c := completion e exit
  [.publish id c result, .send (some (delivered c result)), match terminal with
    | some handle => .ended handle exit
    | none => .retire id]

def created {α : Type} (id : α) (handle : Nat) (e : End) (exit : Exit)
    (result : Option MarkerFile.Publication) : List (Handoff α) :=
  match result with
  | some r => if e.incomplete then [.ended handle exit]
               else [.publish id (completion e exit) r, .ended handle exit]
  | none => [.ended handle exit]

theorem unsaved (e : End) (exit : Exit) (prepared written linked : Bool) :
    let c := completion e exit
    (delivered c (MarkerFile.publish c prepared written linked)).unsaved =
      !(prepared && written && linked) := by
  cases prepared <;> cases written <;> cases linked <;> rfl

end V2.OutputLog

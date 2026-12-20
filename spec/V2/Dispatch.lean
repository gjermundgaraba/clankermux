import V2.Access
import V2.Writing
import V2.Discovery

namespace V2.Dispatch

inductive Origin where
  | access | parse | lookup | handler | completion | cancellation | replacement
  deriving DecidableEq

structure Failure where
  origin : Origin
  code : ErrorCode
  message : String
  deriving DecidableEq

inductive Action (R : Type) where
  | reject (reason : Failure)
  | reply (payload : R)
  | empty
  | page
  | subscribe (first : Bool)
  | deferred

structure Outcome (R : Type) where
  id : Int
  action : Action R
  subscribed : Bool

variable {R : Type}

def receivesId (m : Method) : Bool :=
  match m with
  | .send | .wait | .follow | .cancel | .list | .subscribe => true
  | _ => false

def Body (R : Type) : Method → Type
  | .send | .wait | .follow | .stop | .remove | .list | .subscribe => Unit
  | .run | .create | .inspect | .end | .signal | .label | .resize | .read | .tail
  | .record | .cancel | .detach | .ack | .describe => R

def handoff (m : Method) (prior : Bool) (installed : Bool)
    (returned : Except Failure (Body R m)) : Action R × Bool :=
  match returned with
  | .error reason => (.reject reason, prior)
  | .ok value =>
    match m, value with
    | .send, _ | .wait, _ | .follow, _ => (.deferred, prior)
    | .stop, _ | .remove, _ => (.empty, prior)
    | .list, _ => (.page, prior)
    | .subscribe, _ => (.subscribe (!prior), prior || installed)
    | .run, x | .create, x | .inspect, x | .end, x | .signal, x | .label, x | .resize, x
    | .read, x | .tail, x | .record, x | .cancel, x | .detach, x | .ack, x | .describe, x =>
      (.reply x, prior)

def invoke (id : Int) (m : Method) (prior installed : Bool) (returned : Except Failure (Body R m)) :
    Outcome R :=
  let (action, subscribed) := handoff (R := R) m prior installed returned
  ⟨id, action, subscribed⟩

theorem subscription (id : Int) (prior installed : Bool) :
    invoke (R := R) id .subscribe prior installed (.ok ()) =
      ⟨id, .subscribe (!prior), prior || installed⟩ := rfl

theorem rejected (id : Int) (m : Method) (prior installed : Bool) (reason : Failure) :
    invoke (R := R) id m prior installed (.error reason) = ⟨id, .reject reason, prior⟩ := rfl

theorem scheduling (id : Int) (m : Method) (prior installed : Bool) (returned : Except Failure (Body R m)) :
    (invoke (R := R) id m prior installed returned).action = .deferred ↔
      (m = .send ∨ m = .wait ∨ m = .follow) ∧ returned.isOk := by
  cases m <;> cases returned <;> simp [invoke, handoff, Except.isOk, Except.toBool]

inductive Entry where
  | deny (reason : Failure)
  | call (m : Method)

def deniedMessage := "operation not allowed on this connection"

def entry (allowed : Bool) (name : String) (malformed : Option String) : Entry :=
  if !allowed then .deny ⟨.access, .readOnly, deniedMessage⟩ else
  match Method.parse name with
  | none => .deny ⟨.parse, .invalidRequest, "unknown method " ++ name⟩
  | some m => match malformed with
    | some e => .deny ⟨.parse, .invalidRequest, "bad params: " ++ e⟩
    | none => .call m

theorem permitted (allowed : Bool) (name : String) (issue : Option String) (m : Method) :
    entry allowed name issue = .call m ↔ allowed = true ∧ name = m.name ∧ issue = none := by
  cases allowed <;> cases h : Method.parse name <;> cases issue <;> simp [entry, h]
  · exact fun same => absurd (same ▸ h) (by rw [(Method.parse_iff _ m).mpr rfl]; simp)
  · constructor
    · rintro rfl;exact ((Method.parse_iff _ _).mp h).symm
    · intro same;exact Option.some.inj (h.symm.trans ((Method.parse_iff _ m).mpr same.symm))

structure State (Visible Local : Type) where
  visible : Visible
  localState : Local

def legal {Visible Local : Type} (m : Method) (before after : State Visible Local) :=
  m.kind = .read → before.visible = after.visible

def offer (id : Int) (limit size errorSize : Nat) : Except Failure R → Int × Except Failure R
  | .error f => (id, .error {f with message := Writing.detail limit errorSize f.message "error details exceed max_frame"})
  | .ok r =>
    match Writing.reply limit size id r with
    | (key, .ok value) => (key, .ok value)
    | (key, .error code) => (key, .error ⟨.replacement, code,
        Writing.detail limit errorSize "reply exceeds max_frame" "error details exceed max_frame"⟩)

def advertised (m : Method) (id : Int) (encode : R → Json) : Except Failure R → Bool
  | .ok value => Payload.result .send m (encode value)
  | .error f => (Payload.advertisedErrors m).contains f.code &&
      Payload.frame .send .error (Payload.errorObject (some id) f.code f.message)

end V2.Dispatch

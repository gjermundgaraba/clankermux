import V2.Dispatch
import V2.Pending

namespace V2.Dispatch

def handlerFailure (m : Method) : ErrorCode → Bool
  | .invalidRequest => match m with
    | .run | .create | .resize | .read | .tail | .record | .send | .wait | .subscribe => true
    | _ => false
  | .limitExceeded => match m with
    | .run | .create | .label | .tail | .detach => true
    | _ => false
  | .noSuchSession => match m with
    | .stop | .inspect | .end | .signal | .remove | .label | .resize | .read | .tail
    | .record | .send | .wait | .detach | .ack => true
    | _ => false
  | .noSuchAttachment => m == .detach
  | .notRunning => m == .end || m == .signal || m == .resize || m == .send
  | .running => m == .remove
  | .signalFailed => m == .end || m == .signal
  | .inputOverflow => m == .send
  | .scopeUnavailable => m == .read
  | .internal => match m with
    | .run | .create | .remove | .label | .read | .record | .send | .ack => true
    | _ => false
  | _ => false

def completionFailure (m : Method) (c : ErrorCode) : Bool :=
  match m with
  | .follow => c == .invalidRequest || c == .noSuchSession || c == .internal
  | .send | .wait =>
    c == .noSuchSession || c == .notRunning || (m == .send && c == .internal)
  | _ => false

def failureAt (m : Method) (source : Origin) (c : ErrorCode) : Bool :=
  match source with
  | .access => c == .readOnly
  | .parse => c == .invalidRequest
  | .lookup => (m == .signal || m == .describe) && c == .invalidRequest
  | .handler => handlerFailure m c
  | .completion => completionFailure m c
  | .cancellation => Pending.cancellable m true && c == .cancelled
  | .replacement => c == .limitExceeded

def listsSizeLimit (m : Method) : Bool :=
  (Payload.advertisedErrors m).contains .limitExceeded

theorem listedSource (m : Method) (c : ErrorCode) (listed : c ∈ Payload.advertisedErrors m) :
    failureAt m .access c ∨ failureAt m .parse c ∨ failureAt m .lookup c ∨
      failureAt m .handler c ∨ failureAt m .completion c ∨ failureAt m .cancellation c ∨
      failureAt m .replacement c ∨
      (m = .tail ∧ c = .internal) := by
  have all : (Payload.advertisedErrors m).all (fun e =>
      failureAt m .access e || failureAt m .parse e || failureAt m .lookup e ||
      failureAt m .handler e || failureAt m .completion e || failureAt m .cancellation e ||
      failureAt m .replacement e ||
      decide (m = .tail ∧ e = .internal)) := by
    cases m <;> decide
  simpa only [Bool.or_eq_true, or_assoc, decide_eq_true_eq] using List.all_eq_true.mp all c listed

theorem unlistedFailure (m : Method) (source : Origin) (c : ErrorCode)
    (atSource : failureAt m source c) :
    c ∉ Payload.advertisedErrors m ↔
      (source = .access ∧ m.minAccess = .watch) ∨
      (source = .replacement ∧ listsSizeLimit m = false) := by
  have all : ErrorCode.all.all (fun e => decide (failureAt m source e →
      (e ∉ Payload.advertisedErrors m ↔
        (source = .access ∧ m.minAccess = .watch) ∨
        (source = .replacement ∧ listsSizeLimit m = false)))) := by
    cases source <;> cases m <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp all c c.listed) atSource

variable {R : Type} {id : Int}

theorem failureAdvertised (m : Method) (encode : R → Json) (f : Failure)
    (fit : -(2^63) ≤ id ∧ id < 2^63) :
    advertised m id encode (.error f) ↔ f.code ∈ Payload.advertisedErrors m := by
  have shape := Payload.errorShape (some id) f.code f.message (by simpa)
  simp [advertised, shape]

theorem offerAdvertised (m : Method) (encode : R → Json) (limit size errorSize : Nat)
    (result : Except Failure R) (fit : -(2^63) ≤ id ∧ id < 2^63) :
    advertised m id encode (offer id limit size errorSize result).2 =
      match result with
      | .ok r => if size ≤ limit then Payload.result .send m (encode r) else listsSizeLimit m
      | .error f => (Payload.advertisedErrors m).contains f.code := by
  cases result with
  | error f =>
    apply Bool.eq_iff_iff.mpr
    simp [offer, failureAdvertised _ _ _ fit]
  | ok r =>
    by_cases small : size ≤ limit
    · simp [offer, Writing.reply, small, advertised]
    apply Bool.eq_iff_iff.mpr
    simp only [offer, Writing.reply, ite_eq_right small, failureAdvertised _ _ _ fit]
    cases m <;> decide

theorem scopedDescribe {a : Authority} (here : List Access.OpenHandle) (target : String)
    (scope : a.scope = some target) (session : Option String) (malformed : Option String)
    (encode : R → Json) (fit : -(2^63) ≤ id ∧ id < 2^63) :
    ∃ f, entry (Access.permits a here "describe" session) "describe" malformed = .deny f ∧
      f.origin = .access ∧ f.code = .readOnly ∧
      advertised .describe id encode (.error f) = false := by
  have denied : Access.permits a here "describe" session = false := by
    apply Bool.eq_false_iff.mpr
    intro allowed
    have h := (Access.scopedTarget scope allowed).2
    simp at h
  rw [denied]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro listed
  have := (failureAdvertised _ _ _ fit).mp listed
  simp [Payload.advertisedErrors] at this

end V2.Dispatch

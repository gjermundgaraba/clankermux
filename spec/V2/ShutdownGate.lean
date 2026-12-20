import V2.Connection
import V2.Opening
import V2.Pending
import V2.AttachmentEnd
import V2.Pages

namespace V2.ShutdownGate

inductive Call where
  | create
  | run (logging : Bool)
  | remove
  | label (bytes limit : Nat) (found : Bool)
  | ack (found : Bool)
  deriving DecidableEq, Repr

def Call.method : Call → Method
  | .create => .create
  | .run _ => .run
  | .remove => .remove
  | .label .. => .label
  | .ack _ => .ack

def Call.ready : Call → Prop
  | .run logging => logging
  | .label n cap found => n ≤ cap ∧ found
  | .ack found => found
  | .create | .remove => True

def denied : Call → ErrorCode
  | .run false => .invalidRequest
  | .label n cap found =>
    if n > cap then .limitExceeded else if found then .internal else .noSuchSession
  | .ack false => .noSuchSession
  | _ => .internal

def opening (previous : Option Access.OpenHandle) : ErrorCode :=
  if Opening.slot previous = .occupied then .channelInUse else .internal

def request (peer : Authority) (handles : List Access.OpenHandle) (id : Int)
    (target : Option String) (call : Call) (typed : Bool) : Pending.Terminal :=
  match Access.admit peer handles ⟨id, call.method.name, target⟩ with
  | .reject i code => .reject i code
  | .dispatch i => .reject i (if typed then denied call else .invalidRequest)

theorem authority (peer : Authority) (handles : List Access.OpenHandle) (target : Option String)
    (call : Call) :
    Access.permits peer handles call.method.name target = decide (peer = .control) := by
  have parsed := (Method.parse_iff call.method.name call.method).mpr rfl
  cases peer <;> cases call <;>
    simp [Access.permits, Access.inScope, Authority.scope, Method.minAccess, Access.scopedMethod,
      parsed, Call.method] at * <;>
    first | rfl | rename_i scope; cases scope <;> simp_all

theorem priority (peer : Authority) (handles : List Access.OpenHandle) (id : Int)
    (target : Option String) (call : Call) (typed : Bool) :
    request peer handles id target call typed =
      .reject id (if peer ≠ .control then .readOnly
                  else if typed then denied call else .invalidRequest) := by
  by_cases h : peer = .control <;> simp [request, Access.admit, authority, h]

theorem shutdown (handles : List Access.OpenHandle) (id : Int) (target : Option String)
    (call : Call) :
    request .control handles id target call true = .reject id .internal ↔ call.ready := by
  rw [priority]
  cases call <;> simp [Call.ready, denied]
  all_goals repeat' first | split | simp_all
  omega

theorem channel (previous : Option Access.OpenHandle) (id : Nat) :
    opening previous = .internal ↔ Connection.live (previous.map (id, ·)) = none := by
  rcases previous with _ | ⟨_, _, finished, ending⟩
  · simp [opening, Opening.slot, Connection.live]
  cases finished <;> cases ending <;> simp [opening, Opening.slot, Connection.live]

theorem remove (status : Option Status) :
    AttachmentEnd.removeGuard true status = some (denied .remove) := rfl

theorem metadata (rows : Pages.Registry) (limit : Nat) (id value : String) :
    ∃ err, Pages.label rows limit true id value = .error err ∧
      err.code = denied (.label value.utf8ByteSize limit (Pages.inspect rows id).isSome) := by
  unfold Pages.label
  cases Pages.inspect rows id <;> split <;> simp_all [Pages.LabelError.code, denied]

theorem pending (s : Pending.State) (id : Int) (claim : Pending.Claim) (active : Pending.State)
    (registered : Pending.ticket s id .wait false = some (claim, active)) :
    Pending.finish active claim none =
      ([.answer id], Pending.remove (Pending.register s id).2 id) ∧
    Pending.finish (Pending.disconnect active) claim none = ([], Pending.disconnect active) := by
  simp only [Pending.ticket, Pending.cancellable, ↓reduceIte, Option.some.injEq,
    Pending.register, Prod.mk.injEq] at registered
  rcases registered with ⟨rfl, rfl⟩
  simp [Pending.finish, Pending.register, Pending.disconnect]

theorem overlap :
    request (.watch none) [] 1 none (.run false) false = .reject 1 .readOnly ∧
    request .control [] 1 none (.run false) true = .reject 1 .invalidRequest ∧
    request .control [] 2 none .create false = .reject 2 .invalidRequest ∧
    denied (.label 3 2 false) = .limitExceeded ∧
    denied (.label 2 2 false) = .noSuchSession ∧ denied (.ack false) = .noSuchSession ∧
    opening (some ⟨none, true, false, false⟩) = .channelInUse ∧
    opening (some ⟨none, true, false, true⟩) = .internal := by decide +kernel

end V2.ShutdownGate

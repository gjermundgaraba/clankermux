import V2.Access
import V2.Errors
import V2.Stream
import V2.Size

namespace V2.Opening

structure Resume where
  incarnation : String
  cursor : Cursor
  deriving DecidableEq, Repr

structure Viewport where
  dimensions : Size.Dimensions
  cellWidth : Option Nat
  cellHeight : Option Nat
  deriving DecidableEq, Repr

def defaultReadOnly : Bool := false

structure Request where
  session : String
  readOnly : Bool := defaultReadOnly
  viewport : Option Viewport
  profile : Option Size.Profile
  resume : Option Resume
  deriving DecidableEq, Repr

inductive Slot where
  | free
  | occupied
  | join
  deriving DecidableEq, Repr

def slot : Option Access.OpenHandle → Slot
  | none => .free
  | some h => if h.finished || h.ending then .join else .occupied

inductive Collision where
  | endPrevious
  | directError
  deriving DecidableEq, Repr

def collision (previousAccepted : Bool) : Collision :=
  if previousAccepted then .endPrevious else .directError

def decode (stopping : Bool) (request : Option Request) : Except ErrorCode Request :=
  if stopping then .error .internal
  else match request with
    | none => .error .invalidRequest
    | some r => .ok r

def searched (r : Request) : Option String :=
  if r.viewport.any (fun v => decide (¬ Size.valid v.dimensions)) then none else some r.session

def validate (r : Request) (found : Bool) (engine : Option String)
    (expected : String) : Except ErrorCode Unit :=
  if r.viewport.any (fun v => decide (¬ Size.valid v.dimensions)) then .error .invalidRequest
  else if !found then .error .noSuchSession
  else if engine ≠ some expected then .error .engineMismatch
  else .ok ()

def authorize (authority : Authority) (r : Request) : Except ErrorCode Request := do
  let readOnly ← Access.openDecision authority r.session r.readOnly
  return { r with readOnly }

def candidate (incarnation : String) (latest : Nat) (resume : Option Resume) :
    Except ErrorCode (Option Cursor) :=
  match resume with
  | some r =>
    if r.incarnation = incarnation then
      if latest < r.cursor.marker then .error .invalidRequest else .ok (some r.cursor)
    else .ok none
  | none => .ok none

inductive Effect where
  | none
  | profile (p : Size.Profile)
  | report (viewport : Viewport) (profile : Option Size.Profile)
  deriving DecidableEq, Repr

def effect (r : Request) (running : Bool) : Effect :=
  if r.readOnly || !running then .none
  else match r.viewport, r.profile with
    | some v, p => .report v p
    | none, some p => .profile p
    | none, none => .none

structure Session where
  count : Nat
  latest : Nat
  running : Bool
  deriving DecidableEq, Repr

structure Admission where
  session : String
  readOnly : Bool
  resume : Option Cursor
  apply : Effect
  deriving DecidableEq, Repr

def accept (r : Request) (s : Session) (limit : Nat) (incarnation : String) :
    Except ErrorCode Admission := do
  if limit ≤ s.count then throw .limitExceeded
  let resume ← candidate incarnation s.latest r.resume
  return ⟨r.session, r.readOnly, resume, effect r s.running⟩

structure Context where
  authority : Authority
  engine : Option String
  expected : String
  incarnation : String
  limit : Nat
  deriving DecidableEq, Repr

def preflight (ctx : Context) (state : Slot) (stopping : Bool) (request : Option Request)
    (session : Option Session) : Except ErrorCode (Request × Session) := do
  if state = .occupied then throw .channelInUse
  let r ← decode stopping request
  let r ← authorize ctx.authority r
  validate r session.isSome ctx.engine ctx.expected
  match session with
  | none => throw .noSuchSession
  | some s => return (r, s)

def process (ctx : Context) (state : Slot) (stopping : Bool) (request : Option Request)
    (session : Option Session) : Except ErrorCode Admission := do
  let (r, s) ← preflight ctx state stopping request session
  accept r s ctx.limit ctx.incarnation

theorem stopping (ctx : Context) (state : Slot) (request : Option Request) (session : Option Session) :
    process ctx state true request session =
      .error (if state = .occupied then .channelInUse else .internal) := by
  cases state <;> rfl


def Admission.handle (a : Admission) : Access.OpenHandle :=
  ⟨some a.session, a.readOnly, false, false⟩

theorem reused (ctx state stopping request session) (busy : state = Slot.occupied) :
    process ctx state stopping request session = .error .channelInUse := by
  subst state
  rfl

theorem expired (id old : String) (latest : Nat) (c : Cursor) (changed : id ≠ old) :
    candidate id latest (some ⟨old, c⟩) = .ok none := by
  simp [candidate, Ne.symm changed]

theorem future (r : Request) (s : Session) (limit : Nat) (id : String) (c : Cursor)
    (space : s.count < limit) (offered : r.resume = some ⟨id, c⟩)
    (above : s.latest < c.marker) :
    accept r s limit id = .error .invalidRequest := by
  simp [accept, Nat.not_le_of_gt space, offered, candidate, above]
  rfl

theorem noReport (r : Request) (running : Bool)
    (disabled : r.readOnly ∨ !running) : effect r running = .none := by
  unfold effect
  rw [ite_eq_left ((Bool.or_eq_true _ _).mpr disabled)]


structure Attempt where
  context : Context
  state : Slot
  stopping : Bool
  request : Option Request
  session : Option Session

def Attempt.ticket (x : Attempt) (prior : Nat) : Option Nat :=
  match preflight x.context x.state x.stopping x.request x.session with
  | .error _ => none
  | .ok _ => some prior

def Attempt.reply (x : Attempt) :=
  process x.context x.state x.stopping x.request x.session

theorem Attempt.reserved {x : Attempt} {a : Admission} (accepted : x.reply = .ok a) (prior : Nat) :
    x.ticket prior = some prior := by
  unfold ticket
  unfold reply process at accepted
  cases ready : preflight x.context x.state x.stopping x.request x.session with
  | error e => rw [ready] at accepted; contradiction
  | ok pair => rfl

theorem Attempt.rejected {x : Attempt} {p : Request} {target : Session} {code : ErrorCode}
    (ready : preflight x.context x.state x.stopping x.request x.session = .ok (p, target))
    (check : accept p target x.context.limit x.context.incarnation = .error code) (prior : Nat) :
    x.ticket prior = some prior ∧ x.reply = .error code := by
  unfold ticket reply process
  rw [ready]
  exact ⟨rfl, check⟩

end V2.Opening

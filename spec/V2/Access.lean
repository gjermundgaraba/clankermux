import V2.Errors

namespace V2

inductive Method where
  | run | follow | stop | create | list | inspect | «end» | signal | remove | label
  | resize | read | tail | record | send | wait | cancel | detach | subscribe | ack | describe
  deriving DecidableEq, Repr

inductive MethodAccess where
  | watch | interact | control
  deriving DecidableEq, Repr

inductive MethodClass where
  | read | mutation | stream
  deriving DecidableEq, Repr

def MethodClass.name : MethodClass → String
  | .read => "read"
  | .mutation => "mutation"
  | .stream => "stream"

def MethodAccess.name : MethodAccess → String
  | .watch => "watch"
  | .interact => "interact"
  | .control => "control"

namespace Method

def all : List Method :=
  [.run, .follow, .stop, .create, .list, .inspect, .end, .signal, .remove, .label,
   .resize, .read, .tail, .record, .send, .wait, .cancel, .detach, .subscribe, .ack, .describe]

def name : Method → String
  | .run => "run"
  | .follow => "follow"
  | .stop => "stop"
  | .create => "create"
  | .list => "list"
  | .inspect => "inspect"
  | .end => "end"
  | .signal => "signal"
  | .remove => "remove"
  | .label => "label"
  | .resize => "resize"
  | .read => "read"
  | .tail => "tail"
  | .record => "record"
  | .send => "send"
  | .wait => "wait"
  | .cancel => "cancel"
  | .detach => "detach"
  | .subscribe => "subscribe"
  | .ack => "ack"
  | .describe => "describe"

def parse (s : String) : Option Method := all.find? (fun m => s == m.name)

def minAccess : Method → MethodAccess
  | .list | .inspect | .read | .tail | .subscribe | .describe => .watch
  | .send => .interact
  | .run | .follow | .stop | .create | .end | .signal | .remove | .label | .resize
  | .record | .wait | .cancel | .detach | .ack => .control

def kind : Method → MethodClass
  | .follow | .list | .inspect | .read | .tail | .record | .wait | .describe => .read
  | .subscribe => .stream
  | .run | .stop | .create | .end | .signal | .remove | .label | .resize
  | .send | .cancel | .detach | .ack => .mutation

theorem listed (m : Method) : m ∈ all := by cases m <;> decide

theorem uniqueNames : (all.map name).Nodup := by decide

theorem parse_iff (s : String) (m : Method) : parse s = some m ↔ m.name = s := by
  constructor
  · intro h
    exact Eq.symm (eq_of_beq (List.find?_some (p := fun n : Method => s == n.name) h))
  · rintro rfl
    cases m <;> decide

end Method

inductive Authority where
  | control
  | watch (scope : Option String)
  | interact (scope : Option String)
  deriving DecidableEq, Repr

def Authority.scope : Authority → Option String
  | .control => none
  | .watch target | .interact target => target

namespace Access

structure OpenHandle where
  session : Option String
  readOnly : Bool
  finished : Bool
  ending : Bool
  deriving DecidableEq, Repr

def OpenHandle.writes (target : String) (h : OpenHandle) : Bool :=
  !h.readOnly && !h.finished && !h.ending && h.session == some target

def openDecision (a : Authority) (target : String) (requested : Bool) : Except ErrorCode Bool :=
  if a.scope.any (· != target) then .error .invalidRequest else
    match a with
    | .watch _ => .ok true
    | _ => .ok requested

def scopedMethod (name : String) : Bool :=
  match Method.parse name with
  | some .inspect | some .read | some .tail | some .send => true
  | _ => false

def inScope (a : Authority) (name : String) (session : Option String) : Bool :=
  match a.scope with
  | none => true
  | some id => scopedMethod name && session == some id

def permits (a : Authority) (localHandles : List OpenHandle) (name : String)
    (session : Option String) : Bool :=
  inScope a name session &&
    match a, (Method.parse name).map Method.minAccess with
    | .control, _ | _, some .watch => true
    | .interact _, some .interact =>
      session.any fun id => localHandles.any (OpenHandle.writes id)
    | _, _ => false

inductive Write where
  | missing
  | readOnly
  | writable (attachment : Nat) (session : String)
  deriving DecidableEq

def channelWrite : Option (Nat × OpenHandle) → Write
  | none => .missing
  | some (id, h) =>
    if h.finished || h.ending then .missing
    else if h.readOnly then .readOnly
    else match h.session with
      | none => .missing
      | some s => .writable id s

theorem writeRequiresLive {id a : Nat} {h : OpenHandle} {s : String} :
    channelWrite (some (id, h)) = .writable a s ↔ id = a ∧ OpenHandle.writes s h := by
  rcases h with ⟨target, ro, done, ending⟩
  cases target <;> cases ro <;> cases done <;> cases ending <;>
    simp [channelWrite, OpenHandle.writes]

theorem sameConnection (scope : Option String) (here : List OpenHandle) (target : String) :
    permits (.interact scope) here "send" (some target) = true ↔
      (scope = none ∨ scope = some target) ∧
      ∃ h ∈ here, h.readOnly = false ∧ h.finished = false ∧ h.ending = false ∧
        h.session = some target := by
  have parsed : Method.parse "send" = some .send := by decide
  cases scope <;> simp [permits, inScope, scopedMethod, Authority.scope, parsed, Method.minAccess,
    OpenHandle.writes, and_assoc]
  intros; exact eq_comm

theorem restrictedUnknown (a : Authority) (here : List OpenHandle)
    (name : String) (session : Option String) (h : Method.parse name = none) :
    permits a here name session = true ↔ a = .control := by
  cases a <;> simp [permits, inScope, scopedMethod, Authority.scope, h]

theorem scopedTarget {a : Authority} {here name session} {target : String}
    (lock : a.scope = some target) (allowed : permits a here name session = true) :
    session = some target ∧
      (name = "inspect" ∨ name = "read" ∨ name = "tail" ∨ name = "send") := by
  have h := (Bool.and_eq_true _ _).mp allowed |>.1
  simp only [inScope, scopedMethod, lock] at h
  cases e : Method.parse name with
  | none => simp [e] at h
  | some m =>
    have n := (Method.parse_iff name m).mp e
    cases m <;> simp [e] at h <;> simp [h, ← n, Method.name]

theorem interactCannotCancel (scope : Option String) (here : List OpenHandle) (session : Option String) :
    permits (.interact scope) here "cancel" session = false := by
  have parsed : Method.parse "cancel" = some .cancel := by decide
  simp [permits, parsed, Method.minAccess]

structure RequestHead where
  id : Int
  method : String
  session : Option String
  deriving DecidableEq

inductive Decision where
  | dispatch (id : Int)
  | reject (id : Int) (error : ErrorCode)
  deriving DecidableEq

def admit (a : Authority) (here : List OpenHandle) (r : RequestHead) : Decision :=
  if permits a here r.method r.session then .dispatch r.id else .reject r.id .readOnly

theorem beforeParse (a : Authority) (here : List OpenHandle) (r : RequestHead)
    (unknown : Method.parse r.method = none) :
    admit a here r = (if a = .control then .dispatch r.id else .reject r.id .readOnly) := by
  simp [admit, restrictedUnknown a here r.method r.session unknown]

theorem openScope (a : Authority) (target : String) (requested : Bool) :
    openDecision a target requested = .error .invalidRequest ↔ ∃ s, a.scope = some s ∧ s ≠ target := by
  cases a <;> simp [openDecision, Authority.scope] <;> rename_i scope <;> cases scope <;> simp

theorem watchReadOnly (scope : Option String) (s : String) (r effective : Bool)
    (h : openDecision (.watch scope) s r = .ok effective) : effective = true := by
  unfold openDecision at h
  split at h <;> simp_all

theorem localOnly (s : String) (id : Int) :
    let a := Authority.interact (some s)
    let r := RequestHead.mk id "send" (some s)
    admit a [] r = .reject id .readOnly ∧
      admit a [⟨some s, false, false, false⟩] r = .dispatch id := by
  simp [admit, sameConnection]

end Access
end V2

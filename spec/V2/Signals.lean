import V2.Stream
import V2.Errors
import V2.Lifecycle

namespace V2.Signals

inductive Platform where
  | linux
  | darwin
  deriving DecidableEq, Repr

def names (platform : Platform) : List (String × Int) :=
  let posix (name : String) (linux darwin : Int) :=
    (name, if platform = .linux then linux else darwin)
  [("HUP", 1), ("INT", 2), ("QUIT", 3), ("ILL", 4), ("TRAP", 5), ("ABRT", 6),
   posix "BUS" 7 10, ("FPE", 8), ("KILL", 9), posix "USR1" 10 30, ("SEGV", 11),
   posix "USR2" 12 31, ("PIPE", 13), ("ALRM", 14), ("TERM", 15), posix "CHLD" 17 20,
   posix "CONT" 18 19, posix "STOP" 19 17, posix "TSTP" 20 18, ("TTIN", 21),
   ("TTOU", 22), posix "URG" 23 16, ("XCPU", 24), ("XFSZ", 25), ("VTALRM", 26),
   ("PROF", 27), ("WINCH", 28), posix "IO" 29 23, posix "SYS" 31 12]

def bytes (s : String) := s.toByteArray.toList

def bare (name : List UInt8) : List UInt8 :=
  if (bytes "SIG").isPrefixOf name then name.drop 3 else name

def number (platform : Platform) (name : List UInt8) : Option Int :=
  ((names platform).find? (fun row => bytes row.1 == bare name)).map Prod.snd

def nameOf (platform : Platform) (n : Int) : String :=
  ((names platform).find? (fun row => row.2 == n)).elim (toString n) Prod.fst

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem roundTrip (platform : Platform) :
    (names platform).all (fun (name, n) =>
      number platform (bytes name) == some n &&
      number platform (bytes ("SIG" ++ name)) == some n &&
      nameOf platform n == name) = true := by
  cases platform <;> decide +kernel

inductive Request where
  | «end»
  | signal (name : List UInt8)
  deriving DecidableEq, Repr

def requested (platform : Platform) : Request → Option Int
  | .end => some 1
  | .signal name => number platform name

structure Terminal where
  pgid : Nat
  slave : String

inductive Target where
  | group (id : Int)
  | process (id : Int)
  deriving DecidableEq, Repr

structure Attempt where
  target : Target
  signal : Int
  deriving DecidableEq, Repr

abbrev Accepted := Attempt → Bool

def validPid (n : Nat) : Bool := n != 0 && n ≤ 2147483647

def individual (sig : Int) (holders : List Nat) : List Attempt :=
  (holders.filter validPid).map fun (pid : Nat) => ⟨.process pid, sig⟩

def group (sig : Int) (pgid : Nat) : List Attempt :=
  if validPid pgid then [⟨.group pgid, sig⟩] else []

def attempts (sig : Int) (pgid : Nat) (holders : List Nat) (existsGroup : Bool) :=
  group sig pgid ++ if existsGroup then [] else individual sig holders

def onFailure (sig : Int) (pgid : Nat) (holders : List Nat) (accept : Accepted) :=
  attempts sig pgid holders ((group sig pgid).any accept)

structure Reply where
  error : Option ErrorCode
  effects : List Attempt
  deriving DecidableEq, Repr

def answer (calls : List Attempt) (accept : Accepted) : Reply :=
  ⟨if calls.any accept then none else some .signalFailed, calls⟩

def observe (slot : Lifecycle.Slot) (locked : Nat → Lifecycle.Terminal × Terminal) :=
  (Lifecycle.get slot).toOption.map locked

def eligible : Option (Lifecycle.Terminal × Terminal) → Except ErrorCode Terminal
  | none => .error .noSuchSession
  | some (session, tty) => if session.running then .ok tty else .error .notRunning

def control (platform : Platform) (r : Request) (lookup : Except ErrorCode Terminal)
    (holders : String → List Nat) (accept : Accepted) (existsGroup : Bool) : Reply :=
  match requested platform r, lookup with
  | none, _ => ⟨some .invalidRequest, []⟩
  | some _, .error e => ⟨some e, []⟩
  | some sig, .ok tty =>
    answer (attempts sig tty.pgid (holders tty.slave) existsGroup) accept

theorem eligibility (platform : Platform) (slot : Lifecycle.Slot)
    (locked : Nat → Lifecycle.Terminal × Terminal)
    (holders : String → List Nat) (accept : Accepted) (present : Bool) :
    control platform .end (eligible (observe slot locked)) holders accept present =
      match slot.screen with
      | none => ⟨some .noSuchSession, []⟩
      | some n =>
        let (s, tty) := locked n
        if s.resident ∧ s.exitedAt = none then
          answer (attempts 1 tty.pgid (holders tty.slave) present) accept
        else ⟨some .notRunning, []⟩ := by
  cases h : slot.screen with
  | none => simp [control, requested, eligible, observe, Lifecycle.get, Except.toOption, h]
  | some n =>
    cases a : (locked n).1.running <;>
      simp [control, requested, eligible, observe, Lifecycle.get, Except.toOption, h, ← Lifecycle.active, a]

theorem existingGroup (pgid : Nat) (valid : validPid pgid = true)
    (sig : Int) (holders : List Nat) :
    attempts sig pgid holders true = [⟨.group pgid, sig⟩] := by
  simp [attempts, group, valid]

theorem everyHolder (sig : Int) (pgid pid : Nat) (holders : List Nat) :
    ⟨.process pid, sig⟩ ∈ attempts sig pgid holders false ↔
      pid ∈ holders ∧ validPid pid = true := by
  unfold attempts group individual
  split <;> simp <;> grind

theorem fallback (sig : Int) (pgid : Nat) (holders : List Nat) (present : Bool)
    (accept : Accepted) :
    onFailure sig pgid holders accept = attempts sig pgid holders present ↔
      (group sig pgid).any accept = present ∨ individual sig holders = [] := by
  unfold onFailure attempts
  cases found : (group sig pgid).any accept <;> cases present <;> simp <;> exact eq_comm

theorem noSuccess (calls : List Attempt) (accept : Accepted) :
    (answer calls accept).error = some .signalFailed ↔
      ∀ a ∈ calls, accept a = false := by
  simp [answer]

theorem badName (lookup : Except ErrorCode Terminal) (holders : String → List Nat)
    (accept : Accepted) (present : Bool) :
    control .linux (.signal (bytes "SIGSIGHUP")) lookup holders accept present =
      ⟨some .invalidRequest, []⟩ := by
  have h : number .linux (bytes "SIGSIGHUP") = none := by decide +kernel
  simp [control, requested, h]

structure Process where
  pid : Int
  sid : Int
  group : Option Int
  deriving DecidableEq, Repr

def otherGroup (leader : Int) (p : Process) : Option Int :=
  if p.sid = leader ∧ p.pid ≠ 0 then p.group.filter (· != leader) else none

def groups (leader : Int) (rows : List Process) : List Int :=
  leader :: rows.filterMap (otherGroup leader)

theorem boundary (leader target : Int) (rows : List Process) :
    target ∈ groups leader rows ↔ target = leader ∨
      ∃ p ∈ rows, p.sid = leader ∧ p.pid ≠ 0 ∧ p.group = some target ∧ target ≠ leader := by
  simp only [groups, List.mem_cons, List.mem_filterMap]
  apply or_congr_right
  apply exists_congr
  intro p
  unfold otherGroup
  split <;> simp_all [Option.filter_eq_some_iff]

inductive Reap where
  | status (signal code : Option Int)
  | failed
  deriving DecidableEq, Repr

def result (platform : Platform) : Reap → Exit
  | .status (some n) _ => .signal (nameOf platform n)
  | .status none code => .code (code.getD (-1))
  | .failed => .code (-1)

def stopNs : Nat := 5000000000

inductive Action where
  | command (leader signal : Int)
  | timeout (nanoseconds : Nat)
  | wait
  deriving DecidableEq, Repr

inductive First where
  | ready (outcome : Reap)
  | stopped
  deriving DecidableEq, Repr

def timed (ready : Option Reap) (elapsed : Bool) : Option (Option Reap) :=
  if ready.isSome || elapsed then some ready else none

def supervise (leader : Int) (first : First) (during : Option Reap) (after : Reap) :
    List Action × Reap :=
  let clean := Action.command leader 9
  let stop := [Action.command leader 15, .timeout stopNs]
  match first, during with
  | .ready status, _ => ([clean], status)
  | .stopped, some status => (stop ++ [clean], status)
  | .stopped, none => (stop ++ [.command leader 9, .wait, clean], after)

theorem readyWins (leader : Int) (status after : Reap) (elapsed : Bool) :
    timed (some status) elapsed = some (some status) ∧
    supervise leader .stopped (some status) after =
      ([.command leader 15, .timeout 5000000000, .command leader 9], status) := by
  simp [timed, supervise, stopNs]

theorem escalation (leader : Int) (first : First) (during : Option Reap) (after : Reap) :
    Action.wait ∈ (supervise leader first during after).1 ↔ first = .stopped ∧ during = none := by
  cases first <;> cases during <;> simp [supervise]

theorem cleanup (leader : Int) (first : First) (during : Option Reap) (after : Reap) :
    (supervise leader first during after).1.getLast? = some (.command leader 9) := by
  cases first <;> cases during <;> rfl

theorem stoppedExit :
    timed none false = none ∧ timed none true = some none ∧
    supervise 71 .stopped none (.status (some 9) none) =
      ([.command 71 15, .timeout 5000000000, .command 71 9, .wait, .command 71 9], .status (some 9) none) ∧
    result .linux (.status (some 9) none) = .signal "KILL" := by
  decide +kernel

def fromProc (rows : List (Option (Option (Option Int)))) : List Int :=
  rows.filterMap (fun row => row.join.join)

def limitRows {α : Type} (width : Nat) (capacity got : Int) (rows : List α) :=
  rows.take (min (capacity.toNat / width) (got.toNat / width))

def listed (capacity got : Int) (pids : List Int) :=
  (limitRows 4 capacity got pids).filter (· > 0)

def linuxHolder (path : List UInt8) (fds : Option (List (Option (Option (List UInt8))))) :=
  fds.any (·.any (·.any (·.any (· == path))))

def darwinHolder {α : Type} (path : List UInt8) (vnode : Nat) (width capacity got : Int)
    (fds : List (α × Nat)) (inspect : α → Int × List UInt8) :=
  (limitRows 8 capacity got fds).any fun (fd, kind) =>
    let (len, file) := inspect fd
    kind == vnode && len == width && file == path

def selectHolders {α β : Type} (id : α → β) (holds : α → Bool) (pids : List α) :=
  (pids.filter holds).map id

theorem selected {α β : Type} (id : α → β) (holds : α → Bool) (pids : List α) (n : β) :
    n ∈ selectHolders id holds pids ↔ ∃ p ∈ pids, holds p = true ∧ id p = n := by
  simp [selectHolders, and_assoc]

theorem completeOnly (width : Nat) (capacity got : Int) (pids : List Int) :
    (limitRows width capacity got pids).length ≤ capacity.toNat / width ∧
    (limitRows width capacity got pids).length ≤ got.toNat / width := by
  simp [limitRows]
  omega

theorem separate :
    groups 2 [⟨2, 2, some 2⟩, ⟨3, 2, some 3⟩, ⟨4, 4, some 4⟩] = [2, 3] ∧
    linuxHolder [47, 116] (some [none, some none, some (some [47, 116])]) = true ∧
    darwinHolder [47] 1 8 16 15 [(3, 1), (4, 1)] (fun fd => (if fd = 3 then 7 else 8, [47])) =
      false := by
  decide +kernel

theorem responses :
    let running := Except.ok (Terminal.mk 1 "/dev/pts/0")
    let holders := fun _ : String => [2, 0, 3, 2147483648]
    control .linux .end running holders (fun _ => true) true =
      ⟨none, [⟨.group 1, 1⟩]⟩ ∧
    control .linux (.signal (bytes "SIGTERM")) running holders
        (fun a => a.target == .process 2) false =
      ⟨none, [⟨.group 1, 15⟩, ⟨.process 2, 15⟩, ⟨.process 3, 15⟩]⟩ ∧
    (control .linux .end running holders (fun _ => false) false).error = some .signalFailed ∧
    (control .linux .end (.error .notRunning) holders (fun _ => true) true).effects = [] ∧
    result .linux (.status none none) = .code (-1) ∧
    result .linux (.status (some 9) (some 0)) = .signal "KILL" := by
  decide +kernel

end V2.Signals

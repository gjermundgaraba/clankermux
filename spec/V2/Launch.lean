import V2.Errors
import V2.Limits
import V2.Size
import V2.Lifecycle

namespace V2

namespace Launch

inductive Kind where
  | create | plain | interactive
  deriving DecidableEq, Repr

def Kind.managed (k : Kind) := decide (k ≠ .create)
def Kind.terminal (k : Kind) := decide (k ≠ .plain)
def Kind.parkable (k : Kind) := k.terminal && !k.managed

def commandKind (interactive : Bool) : Kind := if interactive then .interactive else .plain

def login (shell home : String) (shellVar homeVar : Option String) : String × String :=
  (if shell.isEmpty then shellVar.getD "/bin/sh" else shell,
   if home.isEmpty then homeVar.getD "/" else home)

abbrev Env := List (String × String)

structure Config where
  limits : Limits
  shell : List String
  home : String
  logging : Bool
  preserve : Bool
  inherited : Env
  socket : String

structure Options where
  label : Option String := none
  cols : Option Nat := none
  rows : Option Nat := none
  onExit : Option OnExit := none
  policy : Option Size.Policy := none
  deriving DecidableEq, Repr

inductive Request where
  | create (argv : Option (List String)) (options : Options)
  | run (argv : List String) (interactive : Bool)
  deriving DecidableEq, Repr

def Request.kind : Request → Kind
  | .create .. => .create
  | .run _ interactive => commandKind interactive

def Request.options : Request → Options
  | .create _ opts => opts
  | .run .. => {}

def Request.arguments (shell : List String) : Request → List String
  | .create args _ => args.getD shell
  | .run args _ => args

def nul (s : String) : Bool := s.toByteArray.toList.any (fun b => b.toNat == 0)

def rejectCommand (limits : Limits) (argv : List String) (cwd : String) (env : Env) :
    Option ErrorCode :=
  if cwd.utf8ByteSize > limits.text ∨ (argv.map String.utf8ByteSize).sum > limits.controlBody
  then some .limitExceeded
  else if argv.isEmpty || argv.any nul || nul cwd || env.any (fun (k,v) => nul k || nul v)
  then some .invalidRequest
  else none

def accepted (preserve : Bool) (inherited env : Env) : Env :=
  if preserve then env.filter (fun (k,_) => (inherited.lookup k).isNone) else env

structure Command where
  id : String
  argv : List String
  cwd : String
  additions : Env
  deriving DecidableEq, Repr

def prepare (c : Config) (stopping : Bool) (id : String)
    (argv : List String) (cwd : Option String) (env : Env) : Except ErrorCode Command :=
  if stopping then .error .internal
  else
    let dir := cwd.getD c.home
    match rejectCommand c.limits argv dir env with
    | some e => .error e
    | none => .ok ⟨id, argv, dir, accepted c.preserve c.inherited env⟩

def admit (c : Config) (stopping : Bool) (id : String) (r : Request)
    (cwd : Option String) (env : Env) : Except ErrorCode Command :=
  if r.kind.managed && !c.logging then .error .invalidRequest
  else prepare c stopping id (r.arguments c.shell) cwd env

structure Screen where
  label : String
  size : Size.Dimensions
  onExit : OnExit
  policy : Size.Policy
  deriving DecidableEq, Repr

def screen (limits : Limits) (o : Options) : Except ErrorCode Screen :=
  let label := o.label.getD ""
  let d : Size.Dimensions := ⟨o.cols.getD 80, o.rows.getD 24⟩
  if label.utf8ByteSize > limits.label then .error .limitExceeded
  else if Size.valid d then .ok ⟨label, d, o.onExit.getD .remove, o.policy.getD .latest⟩
  else .error .invalidRequest

def additions (socket : String) (cmd : Command) (kind : Kind) (name : String) : Option String :=
  if kind.terminal then
    if name = "CLANKERMUX_SESSION" then some cmd.id
    else if name = "CLANKERMUX_SOCKET" then some socket
    else if name = "TERM" then some ((cmd.additions.lookup name).getD "xterm-ghostty")
    else cmd.additions.lookup name
  else cmd.additions.lookup name

def childEnv (c : Config) (cmd : Command) (kind : Kind) (name : String) : Option String :=
  additions c.socket cmd kind name <|> c.inherited.lookup name

inductive SpawnError where
  | notFound | permissionDenied | notADirectory | other
  deriving DecidableEq, Repr

def SpawnError.code : SpawnError → ErrorCode
  | .other => .internal
  | _ => .invalidRequest

inductive Stdio where
  | eofMergedPipe
  | controllingPty (screen : Screen)
  deriving DecidableEq, Repr

structure Start where
  cmd : Command
  kind : Kind
  stdio : Stdio
  log : Option String
  deriving DecidableEq, Repr

structure Observations where
  logPath : Option String
  engineReady : Bool
  spawnError : Option SpawnError

def start (c : Config) (stopping : Bool) (id : String) (r : Request)
    (cwd : Option String) (env : Env) (io : Observations) : Except ErrorCode Start := do
  let cmd ← admit c stopping id r cwd env
  if c.logging && io.logPath.isNone then Except.error ErrorCode.internal
  let stdio ← if r.kind.terminal then do
      let s ← screen c.limits r.options
      if !io.engineReady then Except.error ErrorCode.internal
      pure (.controllingPty s : Stdio)
    else pure .eofMergedPipe
  match io.spawnError with
  | some e => Except.error e.code
  | none => return ⟨cmd, r.kind, stdio, if c.logging then io.logPath else none⟩

def visible (kind : Kind) (shared : α) : Except ErrorCode α :=
  if kind.terminal then .ok shared else .error .noSuchSession

def allocation (kind : Kind) (handle token watch : Nat) (cancelled : Bool) : Lifecycle.Slot :=
  match kind with
  | .create => Lifecycle.standalone handle
  | .interactive => Lifecycle.command (some handle) token cancelled watch
  | .plain => Lifecycle.command none token cancelled watch

def register (outcome : Except ErrorCode Start) (handle token watch : Nat) (cancelled : Bool) :=
  match outcome with
  | .error _ => none
  | .ok s => some (s.cmd.id, allocation s.kind handle token watch cancelled)

theorem parkable (k : Kind) : k.parkable = true ↔ k = .create := by cases k <;> decide

theorem commandValid (l : Limits) (a : List String) (d : String) (e : Env) :
    rejectCommand l a d e = none ↔
      d.utf8ByteSize ≤ l.text ∧ (a.map String.utf8ByteSize).sum ≤ l.controlBody ∧
      a ≠ [] ∧ (∀ s ∈ a, nul s = false) ∧ nul d = false ∧
      (∀ kv ∈ e, nul kv.1 = false ∧ nul kv.2 = false) := by
  rw [rejectCommand]
  have step (p : Prop) [Decidable p] (c : ErrorCode) (o : Option ErrorCode) :
      (if p then some c else o) = none ↔ ¬p ∧ o = none := by split <;> simp_all
  rw [step, step]
  simp [and_assoc]

theorem inheritedIgnored (inherited env : Env) (k : String) (h : inherited.lookup k ≠ none) :
    (accepted true inherited env).lookup k = none := by
  simp [accepted] at h ⊢
  grind

theorem terminalNames (c : Config) (cmd : Command) (k : Kind) (ht : k.terminal) :
    childEnv c cmd k "CLANKERMUX_SESSION" = some cmd.id ∧
    childEnv c cmd k "CLANKERMUX_SOCKET" = some c.socket ∧
    childEnv c cmd k "TERM" = some ((cmd.additions.lookup "TERM").getD "xterm-ghostty") := by
  simp [childEnv, additions, ht]

theorem plainEnv (c : Config) (cmd : Command) (name : String) :
    childEnv c cmd .plain name = (cmd.additions.lookup name <|> c.inherited.lookup name) := rfl

theorem noLaunch (c : Config) (id : String) (r : Request) (cwd : Option String) (env : Env)
    (io : Observations) (handle token watch : Nat) (cancelled : Bool) :
    register (start c true id r cwd env io) handle token watch cancelled = none := by
  unfold start admit
  split <;> rfl

theorem defaultScreen (l : Limits) :
    screen l {} = .ok ⟨"", ⟨80,24⟩, .remove, .latest⟩ := by
  simp [screen, Size.valid]

theorem runNeedsLog (c : Config) (id : String) (argv : List String) (pty : Bool)
    (cwd : Option String) (env : Env) (io : Observations) (stop : Bool) (h : c.logging = false) :
    start c stop id (.run argv pty) cwd env io = .error .invalidRequest := by
  cases pty <;> simp [start, admit, Request.kind, commandKind, Kind.managed, h] <;> rfl

theorem launchExamples :
    let c : Config := ⟨Limits.defaults, ["/bin/sh"], "/", true, true,
      [("TERM","old"), ("X","inherited")], "/s"⟩
    let io : Observations := ⟨some "/log", true, none⟩
    start c false "1" (.run ["echo"] true) none [("TERM","dumb"), ("A","v")] io =
      .ok ⟨⟨"1", ["echo"], "/", [("A","v")]⟩, .interactive,
        .controllingPty ⟨"", ⟨80,24⟩, .remove, .latest⟩, some "/log"⟩ ∧
    start c false "2" (.run ["ls"] false) none [] io =
      .ok ⟨⟨"2", ["ls"], "/", []⟩, .plain, .eofMergedPipe, some "/log"⟩ ∧
    start c false "3" (.create none {}) none [] {io with spawnError := some .permissionDenied} =
      .error .invalidRequest ∧
    start c false "4" (.create (some []) {}) none [] io = .error .invalidRequest ∧
    start c false "5" (.run ["x"] false) none [("TERM","a\x00")] io = .error .invalidRequest := by
  have h : rejectCommand Limits.defaults ["/bin/sh"] "/" [] = none := by decide +kernel
  have h1 : rejectCommand Limits.defaults ["echo"] "/" [("TERM","dumb"), ("A","v")] = none := by decide +kernel
  have h2 : rejectCommand Limits.defaults ["ls"] "/" [] = none := by decide +kernel
  have h3 : rejectCommand Limits.defaults [] "/" [] = some .invalidRequest := by decide +kernel
  have h4 : rejectCommand Limits.defaults ["x"] "/" [("TERM","a\x00")] = some .invalidRequest := by decide +kernel
  simp [start, admit, prepare, Request.kind, Request.arguments, commandKind, Kind.managed,
    h, h1, h2, h3, h4]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


inductive Descriptor where
  | nullInput | writer (pipe : Nat) | slave (pty : Nat)
  deriving DecidableEq, Repr

def Stdio.descriptors (s : Stdio) (handle : Nat) : Descriptor × Descriptor × Descriptor :=
  match s with
  | .eofMergedPipe => (.nullInput, .writer handle, .writer handle)
  | .controllingPty _ => (.slave handle, .slave handle, .slave handle)

theorem noScreenForPipe (c : Config) (id : String) (a : List String) (cwd : Option String)
    (e : Env) (io : Observations) (stop : Bool) (cmd : Command)
    (admitted : admit c stop id (.run a false) cwd e = .ok cmd) (log : String)
    (logged : io.logPath = some log) (spawned : io.spawnError = none) :
    start c stop id (.run a false) cwd e io =
      .ok ⟨cmd,.plain,.eofMergedPipe,some log⟩ := by
  have enabled : c.logging = true := by
    cases h : c.logging
    · simp [admit, Request.kind, commandKind, Kind.managed, h] at admitted
    · rfl
  simp [start, admitted, enabled, logged, spawned, Request.kind, commandKind, Kind.terminal]
  <;> rfl

theorem cwdOfAdmission (c : Config) (stop : Bool) (id : String) (r : Request)
    (d : Option String) (e : Env) (cmd : Command)
    (h : admit c stop id r d e = .ok cmd) : cmd.cwd = d.getD c.home ∧ cmd.id = id := by
  unfold admit prepare at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  grind

theorem successfulStart (c : Config) (stop : Bool) (id : String) (r : Request)
    (d : Option String) (e : Env) (io : Observations) (s : Start)
    (h : start c stop id r d e io = .ok s) :
    admit c stop id r d e = .ok s.cmd ∧ s.kind = r.kind ∧
    if r.kind.terminal then
      ∃ chosen, screen c.limits r.options = .ok chosen ∧
        s.stdio = .controllingPty chosen ∧ io.engineReady = true
    else s.stdio = .eofMergedPipe := by
  unfold start at h
  cases ha : admit c stop id r d e with
  | error err => rw [ha] at h; contradiction
  | ok cmd =>
    rw [ha] at h
    simp [bind, Except.bind, pure, Except.pure] at h
    split at h <;> simp_all
    split at h
    · cases hs : screen c.limits r.options <;> simp [hs] at h <;> grind
    · grind

theorem registerOnce (c : Config) (stop : Bool) (id : String) (r : Request)
    (d : Option String) (e : Env) (io : Observations) (s : Start)
    (h : start c stop id r d e io = .ok s) (handle token watch : Nat) (cancelled : Bool) :
    let inserted := allocation r.kind handle token watch cancelled
    register (start c stop id r d e io) handle token watch cancelled = some (id, inserted) ∧
      Lifecycle.get inserted = visible r.kind handle ∧
      Lifecycle.channel inserted = if r.kind.managed then some (watch, none) else none := by
  obtain ⟨admitted, kind, _⟩ := successfulStart _ _ _ _ _ _ _ _ h
  have idEq := (cwdOfAdmission _ _ _ _ _ _ _ admitted).2
  simp only [register, h, idEq, kind]
  cases r.kind <;> exact ⟨trivial, rfl, rfl⟩

end Launch
end V2

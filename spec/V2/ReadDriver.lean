import V2.ReadReply
import V2.Last
import V2.Recent

namespace V2.Read

structure Request where
  session : String
  scope : Option Scope
  scrollback : Option Nat
  format : Option Format

structure Stamp where
  device : Nat
  inode : Nat
  changed : Int × Int
  length : Nat
  deriving DecidableEq, Repr

structure Key where
  session : String
  rows : Rows
  format : Format
  file : Option Stamp
  deriving DecidableEq, Repr

inductive Body where
  | live (term : Terminal) (x y : Nat) (history : History) (capacity : Nat)
  | parked (offset : Nat) (stamp : Option Stamp) (screen full : Option Terminal)

structure Snapshot where
  revision : Nat
  size : Size.Dimensions
  exited : Bool
  commands : List Command
  body : Body

def Snapshot.status (s : Snapshot) : Status :=
  if s.exited then .exited else match s.body with
  | .live .. => .running
  | .parked .. => .restored

def Snapshot.reply (s : Snapshot) (t : Text) : Reply :=
  let (cursor, offset) := match s.body with
    | .live _ x y h _ => (some (x,y), h.bytes.length)
    | .parked stop .. => (none, stop)
  ⟨t.text, s.size.cols, s.size.rows, cursor, offset, s.status, t.truncated⟩

def screenOnly : Rows → Bool
  | .screen 0 | .alternate => true
  | _ => false

def cacheKey (session : String) (r : Rows) (f : Format) (body : Body) : Except ErrorCode Key := do
  let file ← match r, body with
    | .lastCommand, _ | _, .live .. => pure none
    | _, .parked _ stamp .. => some <$> observe stamp
  return ⟨session, r, f, file⟩

def Snapshot.render (s : Snapshot) (r : Rows) (f : Format) (engine : Last.Engine)
    (scrollback budget : Nat) : Except ErrorCode Text := do
  match r with
  | .lastCommand =>
    let source := match s.body with
      | .live _ _ _ h c => Last.Source.live h c
      | .parked .. => Last.Source.parked
    let bytes ← Last.select s.commands source
    Last.replay engine s.size f scrollback budget bytes
  | _ =>
    let term ← match s.body with
      | .live term .. => pure term
      | .parked _ _ screen full => observe (if screenOnly r then screen else full)
    fromTerminal term r f budget

def read (req : Request) (found : Option Snapshot) (engine : Last.Engine)
    (scrollback budget : Nat) : Except ErrorCode Reply := do
  let rows ← select req.scope req.scrollback
  let some s := found | throw .noSuchSession
  let f := format req.format
  let _ ← cacheKey req.session rows f s.body
  return s.reply (← s.render rows f engine scrollback budget)

theorem invalidFirst (req : Request) (found : Option Snapshot) (engine : Last.Engine)
    (scrollback budget : Nat) (invalid : select req.scope req.scrollback = .error .invalidRequest) :
    read req found engine scrollback budget = .error .invalidRequest := by
  simp [read, invalid, Bind.bind, Except.bind]

theorem parkedCommand (req : Request) (stamp : Option Stamp) (screen full : Option Terminal)
    (revision offset : Nat) (size : Size.Dimensions) (exited : Bool) (commands : List Command)
    (engine : Last.Engine) (scrollback budget : Nat)
    (last : select req.scope req.scrollback = .ok .lastCommand) :
    let s : Snapshot := ⟨revision,size,exited,commands,.parked offset stamp screen full⟩
    read req (some s) engine scrollback budget = do
      let input ← Last.select commands .parked
      let rendered ← Last.replay engine size (format req.format) scrollback budget input
      return s.reply rendered := by
  simp only [read, last, cacheKey, Snapshot.render, Bind.bind, Except.bind, pure, Except.pure]
  cases Last.select commands .parked <;> rfl

theorem rendered {s : Snapshot} {r f engine scrollback budget t}
    (success : s.render r f engine scrollback budget = .ok t) :
    Json.textBytes t.text ≤ budget := by
  unfold Snapshot.render at success
  split at success
  · simp only [Bind.bind, Except.bind] at success
    split at success
    · contradiction
    · exact (Last.formatted _ _ _ _ _ _ _ success).1
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at success
    cases h : s.body <;> simp only [h] at success
    · exact bounded success
    · split at success
      · contradiction
      · exact bounded success

theorem metadata {req : Request} {s : Snapshot} {engine scrollback budget out}
    (success : read req (some s) engine scrollback budget = .ok out) :
    out.cols = s.size.cols ∧ out.rows = s.size.rows ∧ out.status = s.status ∧
    Json.textBytes out.text ≤ budget ∧
    match s.body with
    | .live _ x y h _ => out.cursor = some (x,y) ∧ out.offset = h.bytes.length
    | .parked offset .. => out.cursor = none ∧ out.offset = offset := by
  simp only [read, Bind.bind, Except.bind, pure, Except.pure] at success
  split at success
  · contradiction
  · split at success
    · contradiction
    · split at success
      · contradiction
      · rename_i t renderedOk
        cases success
        cases h : s.body <;> simp [Snapshot.reply,h,rendered renderedOk]

abbrev Cache := List (Recent.Item Key Reply)

def Produced (observations : Key → Nat → Option Snapshot)
    (engine : Last.Engine) (scrollback budget : Nat) (e : Recent.Item Key Reply) : Prop :=
  ∃ s t, observations e.key e.revision = some s ∧
    s.render e.key.rows e.key.format engine scrollback budget = .ok t ∧ s.reply t = e.value

theorem cached {xs : Cache} {key rev value observations engine scrollback budget}
    (issued : ∀ e ∈ xs, Produced observations engine scrollback budget e)
    (found : (Recent.get xs key rev).1 = some value)
    {s : Snapshot} (same : observations key rev = some s) :
    ∃ t, s.render key.rows key.format engine scrollback budget = .ok t ∧ s.reply t = value := by
  obtain ⟨_, e, mem, rfl, rfl, rfl⟩ := Recent.hit _ _ _ _ found
  obtain ⟨prior, t, old, rendered, reply⟩ := issued e mem
  rw [same] at old
  cases old
  exact ⟨t, rendered, reply⟩

theorem keyFields {id rows f body k} (ready : cacheKey id rows f body = .ok k) :
    k.rows = rows ∧ k.format = f := by
  unfold cacheKey at ready
  simp only [Bind.bind,Except.bind,pure,Except.pure] at ready
  split at ready <;> first | (cases ready; exact ⟨rfl,rfl⟩) | (split at ready <;> grind)

theorem reuse {xs : Cache} {req : Request} {s : Snapshot} {key rows value observations engine scrollback budget}
    (issued : ∀ e ∈ xs, Produced observations engine scrollback budget e)
    (scope : select req.scope req.scrollback = .ok rows)
    (stamp : cacheKey req.session rows (format req.format) s.body = .ok key)
    (same : observations key s.revision = some s)
    (hit : (Recent.get xs key s.revision).1 = some value) :
    read req (some s) engine scrollback budget = .ok value := by
  obtain ⟨t, rendered, reply⟩ := cached issued hit same
  have fields := keyFields stamp
  rw [fields.1, fields.2] at rendered
  simp [read, scope, stamp, rendered, reply, Bind.bind, Except.bind, pure, Except.pure]

theorem publish {xs : Cache} {key rev observations engine scrollback budget}
    (issued : ∀ e ∈ xs, Produced observations engine scrollback budget e)
    {s t} (stamp : observations key rev = some s)
    (done : s.render key.rows key.format engine scrollback budget = .ok t)
    (charge : Nat) :
    ∀ e ∈ Recent.insert xs ⟨key, rev, s.reply t, charge⟩, Produced observations engine scrollback budget e := by
  unfold Recent.insert
  split
  · exact issued
  · intro e h
    cases List.mem_append.mp h with
    | inl kept =>
      apply issued e
      exact (List.mem_filter.mp ((Recent.newest _ _).1.subset kept)).1
    | inr new =>
      cases List.mem_singleton.mp new
      exact ⟨s, t, stamp, done, rfl⟩

end V2.Read
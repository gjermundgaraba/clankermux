module
@[expose] public section

namespace V2.Persist

abbrev Path := List String

def formatVersion : Nat := 3
def metadataName := "session.json"
def snapshotName := "snapshot.ghostsnp"
def dirMode : Nat := 0o700
def fileMode : Nat := 0o600

def stateDir (xdg home : Option String) : Path :=
  let base := match xdg with
    | some value => if value.isEmpty then none else some value
    | none => none
  let parent := match base, home with
    | some value, _ => [value]
    | none, some value => [value, ".local/state"]
    | none, none => ["."]
  parent ++ ["clankermux"]

theorem xdgPriority (x : String) (home : Option String) (h : x.isEmpty = false) :
    stateDir (some x) home = [x, "clankermux"] := by simp [stateDir, h]

theorem emptyFallback (home : String) :
    stateDir (some "") (some home) = [home, ".local/state", "clankermux"] ∧
    stateDir none (some home) = [home, ".local/state", "clankermux"] := by
  exact ⟨rfl, rfl⟩

structure Permissions where
  owner : Nat
  mode : Nat

def created (uid mask requested : Nat) : Permissions :=
  ⟨uid, requested - (requested &&& mask)⟩

theorem exactMode (uid mask requested : Nat) (nonzero : 0 < requested) :
    (created uid mask requested).owner = uid ∧
    ((created uid mask requested).mode = requested ↔ requested &&& mask = 0) := by
  simp [created]
  omega

theorem restrictiveMask :
    (created 1000 0o022 0o700).mode = 0o700 ∧
    (created 1000 0o022 0o600).mode = 0o600 ∧
    (created 1000 0o222 0o600).mode = 0o400 := by decide

structure Flags where
  write : Bool := false
  create : Bool := false
  exclusive : Bool := false
  truncate : Bool := false
  mode : Nat := 0o666
  deriving DecidableEq, Repr

inductive Operation where
  | mkdir (path : Path) (parents : Bool) (mode : Nat)
  | file (path : Path) (flags : Flags)
  | lock (path : Path) (exclusive : Bool)
  | unlock (path : Path)
  | directory (path : Path)
  | readMetadata (path : Path)
  | encode
  | write (path : Path) (bytes : List UInt8)
  | sync (path : Path)
  | publish (temp destination : Path)
  | list (path : Path)
  | unlink (path : Path)
  | removeTree (path : Path)
  deriving DecidableEq, Repr

structure World where
  replies : List Bool := []
  trace : List (Operation × Bool) := []
  deriving DecidableEq, Repr

def World.answer (w : World) := w.replies.headD true

def World.issue (w : World) (op : Operation) : World :=
  ⟨w.replies.tail, w.trace ++ [(op, w.answer)]⟩

structure Attempt where
  ok : Bool
  world : World
  deriving DecidableEq, Repr

def run (w : World) : List Operation → Attempt
  | [] => ⟨true, w⟩
  | op :: rest =>
    if w.answer then run (w.issue op) rest else ⟨false, w.issue op⟩

theorem ordered (w : World) (ops : List Operation) :
    let r := run w ops
    if r.ok then r.world.trace = w.trace ++ ops.map (·, true)
    else ∃ done failed rest, ops = done ++ failed :: rest ∧
      r.world.trace = w.trace ++ done.map (·, true) ++ [(failed, false)] := by
  induction ops generalizing w with
  | nil => simp [run]
  | cons op ops ih =>
    cases h : w.answer with
    | false =>
      simp only [run, h, Bool.false_eq_true, ite_false]
      exact ⟨[], op, ops, rfl, by simp [World.issue, h]⟩
    | true =>
      simp only [run, h, ite_true]
      specialize ih (w.issue op)
      dsimp only at ih
      split at ih
      · rename_i ho
        rw [ite_eq_left ho, ih]; simp [World.issue, h]
      · rename_i ho
        obtain ⟨ds, f, rs, eq, trace⟩ := ih
        rw [ite_eq_right ho]
        exact ⟨op :: ds, f, rs, by simp [eq], by rw [trace]; simp [World.issue, h]⟩

def lockPlan (root : Path) : List Operation :=
  [.mkdir root true dirMode,
   .file (root ++ ["lock"]) {write := true, create := true, mode := fileMode},
   .lock (root ++ ["lock"]) true]

theorem admitted (root : Path) (w : World) :
    (run w (lockPlan root)).ok = true ↔
    w.answer = true ∧ (w.replies[1]?).getD true = true ∧ (w.replies[2]?).getD true = true := by
  rcases w with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩, t⟩
  · simp [run, lockPlan, World.issue, World.answer, List.headD]
  · cases a <;> simp [run, lockPlan, World.issue, World.answer, List.headD]
  · cases a <;> cases b <;> simp [run, lockPlan, World.issue, World.answer, List.headD]
  · cases a <;> cases b <;> cases c <;> simp [run, lockPlan, World.issue, World.answer, List.headD]

inductive Lease where
  | vacant | held (server : Nat)
  deriving DecidableEq, Repr

def Lease.start (lease : Lease) (server : Nat) (root : Path) (w : World) : Bool × Lease :=
  match lease with
  | .vacant => if (run w (lockPlan root)).ok then (true, .held server) else (false, .vacant)
  | .held _ => (false, lease)

def Lease.stop (lease : Lease) (server : Nat) (released : Bool) : Lease :=
  match lease with
  | .vacant => .vacant
  | .held owner => if released then if server = owner then .vacant else lease else lease

theorem exclusion (lease : Lease) (contender : Nat) (root : Path) (w : World) :
    let result := lease.start contender root w
    (result.1 = true ↔ lease = .vacant ∧ (run w (lockPlan root)).ok = true) ∧
    result.2 = if result.1 then .held contender else lease := by
  cases lease <;> cases ok : (run w (lockPlan root)).ok <;> simp [Lease.start, ok]

theorem transfer (owner contender : Nat) (root : Path) :
    let lease := Lease.held owner
    let freed := lease.stop owner true
    freed = .vacant ∧
    lease.stop owner false = lease ∧
    (owner ≠ contender → lease.stop contender true = lease) ∧
    freed.start contender root {} = (true, .held contender) ∧
    freed.start contender root {replies := [true, true, false]} = (false, .vacant) := by
  have unlock : (Lease.held owner).stop owner true = .vacant := by
    change (if owner = owner then Lease.vacant else .held owner) = _
    exact ite_eq_left rfl
  refine ⟨unlock, rfl, ?_, ?_, ?_⟩
  · intro h
    change (if contender = owner then Lease.vacant else .held owner) = _
    exact ite_eq_right (Ne.symm h)
  · rw [unlock]; rfl
  · rw [unlock]; rfl

def file (path : Path) (bytes : List UInt8) : List Operation :=
  [.file path {write := true, exclusive := true, mode := fileMode}, .write path bytes, .sync path]

def barrier (dir : Path) : List Operation := [.directory dir, .sync dir]

structure Image where
  generation : Nat
  metadata : List UInt8
  snapshot : List UInt8
  deriving DecidableEq, Repr

structure Commit where
  stage : List Operation
  temp : Path
  destination : Path
  barriers : List Operation
  deriving Repr

def generation (sessions dir temp : Path) (first : Bool) (image : Image) : Commit :=
  { stage := [.encode] ++ file (temp ++ [metadataName]) image.metadata ++
      file (temp ++ [snapshotName]) image.snapshot ++ barrier temp
    temp, destination := dir ++ [toString image.generation]
    barriers := barrier dir ++ if first then barrier sessions else [] }

def metadata (dir : Path) (bytes : List UInt8) : Commit :=
  let temp := dir ++ ["." ++ metadataName]
  { stage := [.encode] ++ file temp bytes
    temp, destination := dir ++ [metadataName], barriers := barrier dir }

inductive Outcome where
  | unpublished | publishedError | saved
  deriving DecidableEq, Repr

def Outcome.ok : Outcome → Bool
  | .saved => true
  | _ => false

def Outcome.published : Outcome → Bool
  | .unpublished => false
  | _ => true

structure Report where
  outcome : Outcome
  world : World
  deriving DecidableEq, Repr

def Report.attempt (r : Report) : Attempt := ⟨r.outcome.ok, r.world⟩

def Commit.replace (c : Commit) := c.stage ++ [.publish c.temp c.destination]

def Commit.perform (c : Commit) (w : World) : Report :=
  let replaced := run w c.replace
  if replaced.ok then
    let flushed := run replaced.world c.barriers
    ⟨if flushed.ok then .saved else .publishedError, flushed.world⟩
  else ⟨.unpublished, replaced.world⟩

theorem publication (c : Commit) (w : World) :
    (c.perform w).outcome.published = true ↔ (run w c.replace).ok = true := by
  simp only [Commit.perform]
  cases (run w c.replace).ok <;> simp
  · rfl
  · split <;> rfl

theorem beforeRename (c : Commit) (w : World)
    (h : (c.perform w).outcome.published = true) :
    (run w c.replace).world.trace = w.trace ++ c.stage.map (·, true) ++
      [(.publish c.temp c.destination, true)] := by
  have p := ordered w c.replace
  simp only [(publication c w).mp h, ite_true] at p
  simpa [Commit.replace] using p

def finish (dir temp : Path) (r : Report) : Report :=
  if r.outcome.ok then
    ⟨if r.world.answer then .saved else .publishedError, r.world.issue (.list dir)⟩
  else ⟨r.outcome, r.world.issue (.removeTree temp)⟩

theorem cleanupPreservesPublication (dir temp : Path) (r : Report) :
    (finish dir temp r).outcome.published = r.outcome.published := by
  cases r with
  | mk o w => cases o <;> cases h : w.answer <;> simp [finish, Outcome.ok, Outcome.published, h]

def save (w : World) (sessions : Path) (id : String) (first : Bool) (image : Image) : Report :=
  let dir := sessions ++ [id]
  let temp := dir ++ ["." ++ toString image.generation]
  let created := w.issue (.mkdir dir true dirMode)
  if w.answer then
    let cleared := created.issue (.removeTree temp)
    let ready := cleared.issue (.mkdir temp false dirMode)
    if cleared.answer then finish dir temp ((generation sessions dir temp first image).perform ready)
    else ⟨.unpublished, ready⟩
  else ⟨.unpublished, created⟩

def rewrite (w : World) (parent : Option Path) (bytes : List UInt8) : Report :=
  match parent with
  | none => ⟨.unpublished, w⟩
  | some dir =>
    let read := w.issue (.readMetadata (dir ++ [metadataName]))
    if w.answer then
      let c := metadata dir bytes
      c.perform (read.issue (.unlink c.temp))
    else ⟨.unpublished, read⟩

def prune (w : World) (generation : Nat) (path : Path) (parsed : Option Nat) : World :=
  match parsed with
  | some n => if n < generation then w.issue (.removeTree path) else w
  | none => w

theorem keepNewest (w : World) (g n : Nat) (path : Path) (h : g ≤ n) :
    prune w g path (some n) = w ∧ prune w g path none = w := by
  simp [prune, Nat.not_lt.mpr h]

structure Entry where
  path : Path
  parsed : Option Nat

def scan (generation : Nat) (w : World) (entries : List Entry) :=
  entries.foldl (fun acc e => prune acc generation e.path e.parsed) w

def Report.sweep (r : Report) (generation : Nat) (entries : List Entry) : Report :=
  if r.outcome.ok then {r with world := scan generation r.world entries} else r

theorem sweepGate (r : Report) (g : Nat) (entries : List Entry) :
    (r.sweep g entries).outcome = r.outcome ∧ (r.outcome.ok = false → r.sweep g entries = r) := by
  cases h : r.outcome.ok <;> simp [Report.sweep, h]

theorem skipNewer (g : Nat) (entries : List Entry) (w : World)
    (fresh : ∀ e ∈ entries, ∀ n, e.parsed = some n → g ≤ n) :
    scan g w entries = w := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    have skip : prune w g e.path e.parsed = w := by
      cases h : e.parsed with
      | none => rfl
      | some n => exact (keepNewest w g n e.path (fresh e (by simp) n h)).1
    simp only [scan, List.foldl_cons, skip]
    exact ih (fun e he => fresh e (by simp [he]))

theorem preservesSelected (w : World) (g : Nat) (selected : Path) (entries : List Entry)
    (identified : ∀ e ∈ entries, e.path = selected → e.parsed = some g)
    (safe : Operation.removeTree selected ∉ w.trace.map Prod.fst) :
    Operation.removeTree selected ∉ (scan g w entries).trace.map Prod.fst := by
  induction entries generalizing w with
  | nil => exact safe
  | cons e es ih =>
    apply ih _ (fun x hx => identified x (by simp [hx]))
    dsimp only
    by_cases target : e.path = selected
    · rw [identified e (by simp) target, (keepNewest w g g e.path (by omega)).1]
      exact safe
    cases e.parsed with
    | none => exact safe
    | some n =>
      simp only [prune]
      split
      · simpa [World.issue, Ne.symm target] using safe
      · exact safe

def visible (old : Option Image) (fresh : Image) (o : Outcome) : Option Image :=
  if o.published then some fresh else old

def replaceMetadata (old : Image) (bytes : List UInt8) (o : Outcome) : Image :=
  if o.published then { old with metadata := bytes } else old

theorem snapshotUnchanged (old : Image) (bytes : List UInt8) (o : Outcome) :
    (replaceMetadata old bytes o).snapshot = old.snapshot ∧
    (replaceMetadata old bytes o).generation = old.generation := by
  cases o <;> exact ⟨rfl, rfl⟩

structure Namespace where
  selected : Option Image
  pending : List (Path × List UInt8) := []

def applyOp (c : Commit) (n : Nat) (s : Namespace) : Operation → Namespace
  | .write path bytes => {s with pending := s.pending ++ [(path, bytes)]}
  | .publish src dst =>
    if src = c.temp ∧ dst = c.destination then
      match s.pending with
      | [(m, metadata), (b, snapshot)] =>
        if m = src ++ [metadataName] ∧ b = src ++ [snapshotName] then
          ⟨some ⟨n, metadata, snapshot⟩, []⟩
        else s
      | [(m, bytes)] =>
        if m = src then ⟨s.selected.map (fun old => {old with metadata := bytes}), []⟩
        else s
      | _ => s
    else s
  | _ => s

def recovered (old : Option Image) (c : Commit) (n cut : Nat) :=
  ((c.replace.take cut).foldl (applyOp c n) {selected := old}).selected

def CutAllowed (c : Commit) (o : Outcome) (cut : Nat) : Prop :=
  (o = .unpublished → cut < c.replace.length) ∧
  (o = .saved → c.replace.length ≤ cut)

theorem generationCrash (old : Option Image) (sessions dir temp : Path) (first : Bool)
    (image : Image) (cut : Nat) :
    recovered old (generation sessions dir temp first image) image.generation cut =
      if cut < (generation sessions dir temp first image).replace.length then old else some image := by
  rcases cut with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [recovered, generation, Commit.replace, file, barrier, applyOp]
  omega

theorem metadataCrash (old : Image) (dir : Path) (bytes : List UInt8) (cut : Nat) :
    recovered (some old) (metadata dir bytes) old.generation cut =
      if cut < (metadata dir bytes).replace.length then some old
      else some {old with metadata := bytes} := by
  rcases cut with _ | _ | _ | _ | _ | k <;>
    simp [recovered, metadata, Commit.replace, file, applyOp]
  omega

theorem noRollbackAfterSuccess (old : Option Image) (sessions dir temp : Path) (first : Bool)
    (image : Image) (w : World) (cut : Nat)
    (h : ((generation sessions dir temp first image).perform w).outcome = .saved)
    (durable : CutAllowed (generation sessions dir temp first image) .saved cut) :
    recovered old (generation sessions dir temp first image) image.generation cut =
      visible old image ((generation sessions dir temp first image).perform w).outcome := by
  rw [generationCrash, h, ite_eq_right (Nat.not_lt.mpr (durable.2 rfl))]
  rfl

theorem retainOnFailure (old : Option Image) (sessions dir temp : Path) (first : Bool)
    (image : Image) (cut : Nat)
    (notRenamed : CutAllowed (generation sessions dir temp first image) .unpublished cut) :
    recovered old (generation sessions dir temp first image) image.generation cut = old := by
  rw [generationCrash, ite_eq_left (notRenamed.1 rfl)]

theorem syncFailure (c : Commit) (w : World)
    (renamed : (run w c.replace).ok = true)
    (failure : (run (run w c.replace).world c.barriers).ok = false) :
    (c.perform w).outcome = .publishedError := by
  simp [Commit.perform, renamed, failure]

theorem noPruneOnFailure (dir temp : Path) (r : Report) (h : r.outcome.ok = false) :
    (finish dir temp r).world.trace = r.world.trace ++ [(.removeTree temp, r.world.answer)] := by
  simp [finish, h, World.issue]

theorem examples :
    let image : Image := ⟨4, [123, 125], [0, 255]⟩
    (save {} ["sessions"] "demo" true image).outcome = .saved ∧
    (save {replies := List.replicate 12 true ++ [false]} ["sessions"] "demo" false image).outcome =
      .unpublished ∧
    (save {replies := List.replicate 14 true ++ [false]} ["sessions"] "demo" false image).outcome =
      .publishedError ∧
    (rewrite {replies := List.replicate 8 true ++ [false]} (some ["4"]) [65]).outcome =
      .publishedError ∧
    (rewrite {} (some ["4"]) [65]).outcome = .saved ∧
    (rewrite {} none [65]).outcome = .unpublished := by
  decide

end V2.Persist

import SaveFileProof
import V2.SaveTurn
import Parking
import Life

open Aeneas Aeneas.Std Result V2.SaveCut

namespace SaveTurn

def gate (limit : Nat) (stopping : Bool) (s : V2.Parking.Schedule)
    (session : shutdown.Session) : Request → Result Gate
  | .shutdown => do
    let request ← Parking.worker session
    match request with
    | .remove => ok .erase
    | .parkLocked => ok .enter
  | mode => do
    let changedOnly ← match mode with
      | .force => parking.changed_only
      | _ => ok true
    let save ← parking.admit (Parking.schedule limit s) stopping changedOnly
    ok (if save then .enter else .skip)

theorem permission (limit : Nat) (stopping : Bool) (s : State) (session : shutdown.Session)
    (held : Life.terminal session.session = s.terminal) (mode : Request) :
    gate limit stopping s.schedule session mode = ok (permit stopping s mode) := by
  cases mode with
  | shutdown =>
    unfold gate
    rw [Parking.workerSave, held]
    unfold permit
    cases V2.Shutdown.finalSave s.terminal <;> simp
  | force | due =>
    simp [gate, parking.changed_only, Parking.admission, permit]

def perform {R : Type} (limit now : Nat) (t : Turn) (path : Option os.Path) (records : R)
    (admit : Gate) := do
  let schedule := Parking.schedule limit t.held.schedule
  match admit with
  | .skip => ok (some parking.Plan.Skip, schedule)
  | .erase => ok (none, schedule)
  | .enter =>
    let (plan, next) ← parking.begin schedule t.held.managed path t.held.label records
      t.held.key.id (Parking.instant limit now)
    ok (some plan, next)

def run {R : Type} (limit now : Nat) (t : Turn) (session : shutdown.Session)
    (path : Option os.Path) (records : R) := do
  let admit ← gate limit t.stopping t.gate.schedule session t.request
  perform limit now t path records admit

def plan {R : Type} (path : Option os.Path) (s : State) (records : R) :
    V2.Parking.Action → Option (parking.Plan R)
  | .delete => none
  | a => some (Parking.plan path s.label records s.key.id a)

theorem begin {R : Type} (limit now : Nat) (t : Turn) (session : shutdown.Session)
    (seen : Life.terminal session.session = t.gate.terminal) (path : Option os.Path)
    (loaded : path.isSome = !t.held.terminal.resident) (records : R) :
    run limit now t session path records =
      ok ((beginTurn t now).map (plan path t.held records) fun next => Parking.schedule limit next.schedule) := by
  simp only [run, permission limit t.stopping t.gate session seen, beginTurn, perform]
  cases permit t.stopping t.gate t.request with
  | skip => simp [plan, Parking.plan]
  | erase => simp [plan]
  | enter =>
    simp [Parking.beginSave, start, loaded]
    cases t.held.managed <;> cases t.held.terminal.resident <;> simp [V2.Parking.beginSave, plan]
    split <;> rfl

def postLock {R : Type} (limit now : Nat) (t : Turn) (session : shutdown.Session)
    (path : Option os.Path) (records : R) (held : Std.U64) (lookup : ShutdownCheck.Lookup) := do
  let admit ← match t.request with
    | .shutdown => gate limit t.stopping t.gate.schedule session .shutdown
    | mode => do
      let changedOnly ← match mode with
        | .force => parking.changed_only
        | _ => ok true
      let target ← parking.park_if ShutdownCheck.get (Parking.schedule limit t.gate.schedule)
        t.stopping changedOnly session.session.removed session.session.id held lookup
      ok (if target.isSome then Gate.enter else Gate.skip)
  perform limit now t path records admit

def handles (lookup : ShutdownCheck.Lookup) (id : String) := (lookup id).map UScalar.val

theorem rechecked {R : Type} (limit now : Nat) (t : Turn) (session : shutdown.Session)
    (seen : Life.terminal session.session = t.gate.terminal) (id : session.session.id = t.gate.key.id)
    (path : Option os.Path) (records : R) (held : Std.U64) (same : held.val = t.gate.key.handle)
    (lookup : ShutdownCheck.Lookup) :
    postLock limit now t session path records held lookup =
      if t.stale (handles lookup) then ok (some parking.Plan.Skip, Parking.schedule limit t.held.schedule)
      else run limit now t session path records := by
  have mark : session.session.removed = t.gate.terminal.removed := congrArg V2.Lifecycle.Terminal.removed seen
  have registered : (lookup t.gate.key.id).map UScalar.val = some t.gate.key.handle ↔
      lookup t.gate.key.id = some held := by
    rw [← same]
    cases lookup t.gate.key.id <;> simp
    exact ⟨fun h => UScalar.eq_of_val_eq h, congrArg UScalar.val⟩
  cases request : t.request with
  | shutdown => simp [postLock, run, Turn.stale, request]
  | force | due =>
    simp [postLock, run, Turn.stale, request, handles, gate, mark, id, parking.changed_only, Parking.admission,
      Parking.parkIf, V2.Shutdown.parkTarget, V2.Shutdown.stale, registered]
    split_ifs <;> simp_all [perform]

theorem observed {R : Type} (limit now : Nat) (t : Turn) (session : shutdown.Session)
    (seen : Life.terminal session.session = t.gate.terminal) (id : session.session.id = t.gate.key.id)
    (path : Option os.Path) (loaded : path.isSome = !t.held.terminal.resident) (records : R)
    (held : Std.U64) (same : held.val = t.gate.key.handle) (lookup : ShutdownCheck.Lookup) :
    postLock limit now t session path records held lookup =
      ok ((postLookup t now (handles lookup)).map (plan path t.held records)
        fun next => Parking.schedule limit next.schedule) := by
  rw [rechecked limit now t session seen id path records held same,
      begin limit now t session seen path loaded records]
  unfold postLookup
  split <;> rfl

private theorem text (s : String) (fits : s.toByteArray.size ≤ Std.U32.max) :
    os.text (toStr s fits) = s := by
  have eq : (os.bytes (toStr s fits)).toArray = s.toByteArray.data := by
    simp only [os.bytes, toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
      List.map_map, Function.comp_def]
    change (s.toByteArray.data.toList.map (fun b : UInt8 => UInt8.ofNat b.toNat)).toArray = _
    simp
  unfold os.text
  rw [eq]
  change String.fromUTF8! s.toByteArray = s
  rw [String.fromUTF8!, dite_eq_left s.isValidUTF8]
  rfl

theorem erase (sys : os.Sys) (root : os.Path) (key : Key)
    (fits : key.id.toByteArray.size ≤ Std.U32.max) :
    persist.remove sys root (toStr key.id fits) =
      ok {sys with world := sys.world.issue (.removeTree (root ++ [key.id]))} := by
  rw [Persist.remove, text]

def afterWrite (sys : os.Sys) (root : os.Path) (key : Key) (fits : key.id.toByteArray.size ≤ Std.U32.max)
    {B F : Type} (result : parking.Finish B F) : Result os.Sys :=
  match result with
  | .Remove _ => persist.remove sys root (toStr key.id fits)
  | _ => ok sys

def rewrite (sys : os.Sys) (path : os.Path) (label : String) (records : Persist.Records)
    (limit tick : Nat) (s : V2.Parking.Schedule) := do
  let (result, after) ← persist.rewrite sys path label records
  let verdict : core.result.Result Unit Unit := match result with
    | .Ok _ => .Ok ()
    | .Err _ => .Err ()
  let (warn, schedule) ← parking.rewritten (Parking.schedule limit s) verdict (Parking.instant limit tick)
  ok (after, warn, schedule)

def edits (sys : os.Sys) (path : os.Path) (label : String) (records : Persist.Records) :=
  V2.Persist.rewrite sys.world (if path.isEmpty then none else some path.dropLast)
    (Persist.encoded sys path label records)

theorem rewriteStep (sys : os.Sys) (path : os.Path) (label : String) (records : Persist.Records)
    (limit tick : Nat) (later : State) :
    let r := edits sys path label records
    rewrite sys path label records limit tick later.schedule =
      ok ({sys with world := r.world}, !r.outcome.ok,
        Parking.schedule limit (rewriteResult later tick r.outcome).schedule) := by
  unfold rewrite
  rw [Persist.rewrite]
  change (do
    let (result, after) ← Persist.result (edits sys path label records).attempt sys
    let verdict : core.result.Result Unit Unit := match result with
      | .Ok _ => .Ok ()
      | .Err _ => .Err ()
    let (warn, schedule) ← parking.rewritten (Parking.schedule limit later.schedule) verdict
      (Parking.instant limit tick)
    ok (after, warn, schedule)) = _
  generalize edits sys path label records = report
  have h := Parking.rewritten limit tick later.schedule report.outcome.ok
  cases eq : report.outcome.ok <;>
    simp [Persist.result, V2.Persist.Report.attempt, eq, rewriteResult] at h ⊢ <;>
    simp [h]

theorem metadata (sys : os.Sys) (path : os.Path) (limit now tick : Nat) (t : Turn)
    (session : shutdown.Session) (seen : Life.terminal session.session = t.gate.terminal)
    (loaded : t.held.terminal.resident = false)
    (action : (beginTurn t now).1 = .metadata)
    (rows : statuscheck.Records) (room : rows.by_id.length ≤ Std.Usize.max)
    (aligned : ProgramProof.table rows = t.held.records)
    (later : State) (same : later.key = t.held.key) :
    ∃ v, os.Records.all rows = ok v ∧
      run limit now t session (some path) v =
        ok (some (.Rewrite path t.held.label v), Parking.schedule limit (beginTurn t now).2.schedule) ∧
      Persist.file (Persist.changed (Persist.storedFile sys path) t.held.label v) =
        revise (Persist.file (Persist.storedFile sys path)) t.held.label t.held.records ∧
      let r := edits sys path t.held.label v
      (rewriteResult later tick r.outcome).key = t.gate.key ∧
      rewrite sys path t.held.label v limit tick later.schedule =
        ok ({sys with world := r.world}, !r.outcome.ok,
          Parking.schedule limit (rewriteResult later tick r.outcome).schedule) := by
  obtain ⟨v, call, all⟩ := Persist.ordered rows room
  rw [aligned] at all
  refine ⟨v, call, ?_, ?_, same.trans t.same.symm, rewriteStep ..⟩
  · rw [begin limit now t session seen (some path) (by simp [loaded]) v]
    simp [Prod.map, action, plan, Parking.plan]
  · simp [Persist.file, Persist.changed, Persist.session, all, revise]

abbrev Bytes := Slice Std.U8

def completed : parking.Finish Bytes persist.ParkFile → V2.Parking.Completion Unit
  | .Skip => .skip
  | .Remove _ => .remove
  | .Warn .. => .warn ()
  | .Done _ => .saved

def translated (status : core.result.Result Unit persist.Error) : core.result.Result Unit Std.U64 :=
  match status with
  | .Ok _ => .Ok ()
  | .Err _ => .Err 0#u64

def saved (sys : os.Sys) (root : os.Path) (f : persist.ParkFile) (n : Std.U64) (bytes : Bytes) :=
  Persist.swept sys n (Persist.saved sys root f n bytes)

def Delivered (sys : os.Sys) (root : os.Path) (s : State)
    (fits : s.key.id.toByteArray.size ≤ Std.U32.max) (f : persist.ParkFile)
    (bytes : Bytes) (last : Std.U64) (ms : Std.I64) (current : lifecycle.Session) : Prop :=
    ∃ (n : Std.U64) (r : parking.Finish Bytes persist.ParkFile),
      let report := saved sys root f n bytes
      let outcome := report.outcome
      let response : core.result.Result Unit persist.Error := if outcome.ok then .Ok () else .Err .Other
      n.val = V2.Parking.generation ms.val s.lastGeneration ∧
      (do let gone ← current.gone
          parking.captured ⟨last⟩ (.Ok (some (bytes, f))) ms (translated response) gone) =
            ok (r, ⟨n⟩) ∧
      Parking.writes r = some (f, n.val, bytes) ∧
      persist.write sys root f n bytes = ok (response, {sys with world := report.world}) ∧
      completed r = decision {s with terminal := Life.terminal current} outcome ∧
      afterWrite {sys with world := report.world} root s.key fits r =
        ok {sys with world := cleanup root s.key (Life.terminal current) report} ∧
      report = Persist.swept sys n (V2.Persist.save sys.world root s.key.id
        (!sys.existsDir (root ++ [s.key.id])) (Persist.image sys f n bytes))

theorem ready (sys : os.Sys) (root : os.Path) (s : State)
    (fits : s.key.id.toByteArray.size ≤ Std.U32.max) (f : persist.ParkFile)
    (id : f.session.id = s.key.id) (bytes : Bytes)
    (last : Std.U64) (prior : last.val = s.lastGeneration) (room : last.val < Std.U64.max)
    (ms : Std.I64) (current : lifecycle.Session) :
    Delivered sys root s fits f bytes last ms current := by
  have fit : UScalar.inBounds .U64 (V2.Parking.generation ms.val last.val) := by
    unfold V2.Parking.generation
    scalar_tac
  let n := UScalar.ofNatCore _ fit
  have hn : n.val = V2.Parking.generation ms.val last.val := UScalar.ofNatCore_val_eq fit
  let report := saved sys root f n bytes
  let err := if report.outcome.ok then none else some 0#u64
  obtain ⟨⟨r, gen⟩, call, result⟩ := Parking.captured last ms (.ready bytes f) err
    (Life.terminal current).gone (by intros; exact room)
  have val : gen.last_generation.val = n.val := by
    rw [hn]; exact congrArg V2.Parking.Finish.last result
  have eq : gen = ⟨n⟩ := by
    cases gen
    exact congrArg parking.Generation.mk (UScalar.eq_of_val_eq val)
  subst gen
  refine ⟨n, r, by rw [← prior, hn], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(Life.classify current).2.1]
    cases h : report.outcome.ok <;> simp [err, translated, h] at call ⊢ <;>
      exact call
  · rw [hn]
    exact congrArg V2.Parking.Finish.write result
  · rw [Persist.write]
    rfl
  · have h := congrArg V2.Parking.Finish.completion result
    change completed r = decision _ report.outcome
    cases r <;> cases gone : (Life.terminal current).gone <;> cases status : report.outcome.ok <;>
      simp [Parking.result, Parking.finish, V2.Parking.captured, err, gone, status, completed, decision] at h ⊢
  · change afterWrite {sys with world := report.world} root s.key fits r =
        ok {sys with world := cleanup root s.key (Life.terminal current) report}
    have h := congrArg V2.Parking.Finish.completion result
    cases r <;> cases gone : (Life.terminal current).gone <;> cases status : report.outcome.ok <;>
      simp [Parking.result, Parking.finish, V2.Parking.captured, err, gone, status, cleanup, afterWrite, erase] at h ⊢
  · simp [saved, Persist.saved, id]

theorem pair (sys : os.Sys) (root : os.Path) (limit now : Nat)
    (t : Turn) (session : shutdown.Session) (seen : Life.terminal session.session = t.gate.terminal)
    (resident : t.held.terminal.resident = true) (action : (beginTurn t now).1 = .pair)
    (s : State) (same : s.key = t.held.key) (fits : s.key.id.toByteArray.size ≤ Std.U32.max)
    (page : entry.pages.Session) (valid : Pages.Valid page)
    (id : page.id = s.key.id) (label : page.label = s.label)
    (rows : statuscheck.Records) (room : rows.by_id.length ≤ Std.Usize.max)
    (aligned : ProgramProof.table rows = s.records)
    (commands : Saved.history.Commands) (fit : commands.list.items.length ≤ Std.Usize.max)
    (engine stamp : String) (bytes : Bytes) (last : Std.U64) (prior : last.val = s.lastGeneration)
    (counter : last.val < Std.U64.max) (ms : Std.I64)
    (recheck : State) (current : lifecycle.Session) (instanceKey : recheck.key = s.key)
    (observed : Life.terminal current = recheck.terminal) :
    let packet := capture s ms.val engine stamp (Pages.full page)
      (commands.list.items.map History.view) (os.bytes bytes)
    ∃ f, run limit now t session none () =
        ok (some (.Capture packet.key.id), Parking.schedule limit (beginTurn t now).2.schedule) ∧
      Persist.exportFile page rows commands stamp engine = ok f ∧
      Persist.file f = packet.file ∧
      packet.file.session.id = recheck.key.id ∧
      Delivered sys root s fits f bytes last ms current ∧
      (recheck.terminal.gone →
        ∀ r, decision {s with terminal := Life.terminal current} r = .remove) := by
  obtain ⟨f, call, image⟩ := Persist.archive page valid rows room commands fit engine stamp
  rw [aligned] at image
  have identity : f.session.id = s.key.id :=
    (congrArg (fun f => f.session.id) image).trans id
  refine ⟨f, ?_, call, ?_, ?_, ready sys root s fits f identity bytes last prior counter ms current, ?_⟩
  · rw [begin limit now t session seen none (by simp [resident]) ()]
    simp [Prod.map, action, plan, Parking.plan, capture, same]
  · rw [image]
    simp only [capture, Pages.full, id, label]
  · exact congrArg Key.id instanceKey.symm
  · intro gone out
    simp [decision, observed, gone]

end SaveTurn

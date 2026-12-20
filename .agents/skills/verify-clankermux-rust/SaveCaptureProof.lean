import V2.SaveCapture
import SaveTurnProof
import SnapshotCapture

open Aeneas Aeneas.Std Result V2.SaveCut
open SnapshotCapture (Bytes Cache Fresh raw)
open RecentProof (Fits strEq)

namespace SaveCapture

structure Locked where
  state : State
  source : entry.snapshot_capture.Session
  live : entry.pages.Live
  resident : source.observed.body = .Live live
  current : state.terminal.resident = true
  valid : Pages.Valid source.observed
  fits : state.key.id.toByteArray.size ≤ Std.U32.max
  id : source.observed.id = state.key.id
  label : source.observed.label = state.label
  policy : (Pages.full source.observed).onExit = state.terminal.onExit
  exitTime : (Pages.full source.observed).exitedAt = state.terminal.exitedAt
  revision : source.revision.val = state.revision
  rows : statuscheck.Records
  room : rows.by_id.length ≤ Std.Usize.max
  records : ProgramProof.table rows = state.records
  commands : Saved.history.Commands
  bound : commands.list.items.length ≤ Std.Usize.max

def Locked.view (x : Locked) := Pages.full x.source.observed

def Locked.shape (x : Locked) : V2.Size.Dimensions := ⟨x.view.cols, x.view.rows⟩

def Locked.history (x : Locked) := x.commands.list.items.map History.view

noncomputable def prepare (x : Locked) : Result persist.Session := do
  let c ← x.commands.current
  let page := x.source.observed
  ok ⟨Persist.selected page c, x.rows, x.commands, Persist.policy page.size_policy⟩

theorem rawBytes (bytes : Bytes) : os.bytes bytes.slice = raw bytes := by
  change (bytes.val.map (fun n => UInt8.ofNat n.val)) = bytes.val.map StreamProof.byte
  exact List.map_congr_left fun n _ => UInt8.ofNat_toNat (x := StreamProof.byte n)

theorem returned (x : Locked) (bytes : Bytes) (stamp engine : String) (f : persist.ParkFile)
    (file : Persist.exportFile x.source.observed x.rows x.commands stamp engine = ok f) :
    ∃ s, prepare x = ok s ∧ persist.take s bytes stamp engine = ok (bytes, f) ∧
      persist.cache_hit s stamp engine (some bytes) = ok (.Ok (some (bytes, f))) ∧
      persist.after_insert s stamp engine bytes = ok (.Ok (some (bytes, f))) := by
  simp only [prepare, Persist.exportFile, History.current, bind_ok] at *
  refine ⟨_, rfl, ?_⟩
  simp only [persist.cache_hit, persist.after_insert, persist.take, file, bind_ok, and_self]

structure Recheck (key : Key) where
  state : State
  terminal : lifecycle.Session
  id : terminal.id = state.key.id
  same : state.key = key
  observed : Life.terminal terminal = state.terminal

structure TurnAt (x : Locked) where
  tick : Nat
  limit : Nat
  turn : Turn
  session : shutdown.Session
  id : session.session.id = turn.gate.key.id
  gate : Life.terminal session.session = turn.gate.terminal
  resident : turn.held.terminal.resident = true
  selected : (beginTurn turn tick).1 = .pair
  same : x.state.key = turn.held.key
  started : x.state.schedule.started = (beginTurn turn tick).2.schedule.started
  exclusive : x.state.lastGeneration = turn.held.lastGeneration

structure Attempt (x : Locked) where
  sys : os.Sys
  root : os.Path
  engine : String
  stamp : String
  millis : Std.I64
  last : Std.U64
  prior : last.val = x.state.lastGeneration
  counter : last.val < Std.U64.max
  turn : TurnAt x
  after : Recheck x.state.key
  serialized : after.state.schedule.started = x.state.schedule.started
  rechecked : after.state.lastGeneration = V2.Parking.generation millis.val x.state.lastGeneration

def packet (x : Locked) (a : Attempt x) (bytes : Bytes) :=
  capture x.state a.millis.val a.engine a.stamp x.view x.history (raw bytes)

def Issued (encodes : V2.SnapshotCapture.Encodes) (screen : Nat)
    (x : Locked) (a : Attempt x) (bytes : Bytes) (h : V2.History) : Prop :=
  let p := packet x a bytes
  let t := a.turn
  SaveTurn.run t.limit t.tick t.turn t.session none () =
    ok (some (.Capture p.key.id), Parking.schedule t.limit (beginTurn t.turn t.tick).2.schedule) ∧
  p.key = ⟨t.session.session.id, t.turn.gate.key.handle⟩ ∧
  p.key = ⟨a.after.terminal.id, a.after.state.key.handle⟩ ∧
  p.generation = V2.Parking.generation a.millis.val t.turn.held.lastGeneration ∧
  p.revision = x.source.revision.val ∧
  p.generation = a.after.state.lastGeneration ∧
  a.after.state.schedule.started = (beginTurn t.turn t.tick).2.schedule.started ∧
  Coherent encodes screen x.state x.view x.history a.engine a.stamp a.millis.val p ∧
  h.Genuine p.file.session.cursor ∧
  ∃ s f, prepare x = ok s ∧ Persist.file f = p.file ∧
    persist.cache_hit s a.stamp a.engine (some bytes) = ok (.Ok (some (bytes, f))) ∧
    persist.after_insert s a.stamp a.engine bytes = ok (.Ok (some (bytes, f))) ∧
    SaveTurn.Delivered a.sys a.root x.state x.fits f bytes.slice a.last a.millis a.after.terminal

theorem ready {encodes : V2.SnapshotCapture.Encodes} {screen : Nat} (x : Locked) (a : Attempt x)
    {c n xs ms} (r : Reachable c n xs ms x.live.stream)
    (bytes : Bytes) (image : encodes screen x.shape (raw bytes)) :
    Issued encodes screen x a bytes (StreamProof.history xs ms) := by
  let t := a.turn
  obtain ⟨f, gate, file, projected, _, written, _⟩ := SaveTurn.pair a.sys a.root t.limit t.tick t.turn
    t.session t.gate t.resident t.selected x.state t.same x.fits x.source.observed x.valid
    x.id x.label x.rows x.room x.records x.commands x.bound a.engine a.stamp bytes.slice
    a.last a.prior a.counter a.millis a.after.state a.after.terminal a.after.same a.after.observed
  rw [rawBytes] at gate projected
  have valid := sameCut x.state x.view x.history a.engine a.stamp a.millis.val (raw bytes)
    x.id x.label x.policy x.exitTime image
  obtain ⟨s, call, _, hit, insert⟩ := returned x bytes a.stamp a.engine f file
  refine ⟨gate, ?_, ?_, ?_, x.revision.symm, a.rechecked.symm, a.serialized.trans t.started, valid, ?_,
    s, f, call, projected, hit, insert, written⟩
  · rw [t.id]; exact t.same.trans t.turn.same.symm
  · rw [a.after.id]; exact a.after.same.symm
  · exact congrArg (V2.Parking.generation a.millis.val) t.exclusive
  change (StreamProof.history xs ms).Genuine (Pages.coords x.source.observed.body)
  rw [x.resident, Pages.history r]
  exact StreamProof.genuine.mpr (Reconnect.endReady r).toAligned

def Sound (x : Locked) (encodes : V2.SnapshotCapture.Encodes) (screen : Nat) (q : Cache) :=
  Fresh encodes screen x.shape x.source.observed.id x.source.revision q

theorem requested {encodes : V2.SnapshotCapture.Encodes} {screen : Nat} (x : Locked) (a : Attempt x)
    {c n xs ms} (r : Reachable c n xs ms x.live.stream)
    {q : Cache} (fresh : Sound x encodes screen q) (fits : Fits q)
    (now deadline : Std.U64) :
    let s := x.source
    let issue := fun bytes => Issued encodes screen x a bytes (StreamProof.history xs ms)
    entry.snapshot_capture.request s = ok (some (x.state.key.id, s.revision)) ∧
    ∃ cached rest, recent.get strEq q x.state.key.id s.revision = ok (cached, rest) ∧
      Fits rest ∧ Sound x encodes screen rest ∧
      match cached with
      | some bytes => rest = q ∧ issue bytes
      | none =>
        (∀ p, persist.cache_hit p a.stamp a.engine none = ok (.Ok none)) ∧
        ∀ (atInsert : Cache) (bytes : Bytes) (size : Std.Usize),
          Fits atInsert → Sound x encodes screen atInsert → encodes screen x.shape (raw bytes) →
          entry.snapshot_capture.normalized (.Ok ()) bytes = ok (.Ok bytes) ∧
          entry.snapshot_capture.encode s (.Ok bytes) size now deadline =
            ok (.Ok (some (x.state.key.id, s.revision, bytes, size))) ∧
          ∃ next, recent.insert strEq atInsert x.state.key.id s.revision bytes size = ok (bytes, next) ∧
            Fits next ∧ Sound x encodes screen next ∧ issue bytes := by
  intro s issue
  have id : x.state.key.id = s.observed.id := x.id.symm
  rw [id]
  obtain ⟨value, rest, get, sub, _, found⟩ :=
    RecentProof.query RecentProof.strings q s.observed.id s.revision fits
  have request := (SnapshotCapture.live x.resident x.valid r (alloc.vec.Vec.new _)).1
  refine ⟨request, value, rest, get, RecentProof.sub (p := rest) fits sub,
    SnapshotCapture.discard fresh rest sub.subset, ?_⟩
  cases value with
  | some bytes =>
    obtain ⟨same, e, mem, key, rev, rfl⟩ := found bytes rfl
    exact ⟨same, ready x a r e.value ((fresh e mem key).2 rev)⟩
  | none =>
    refine ⟨fun _ => rfl, ?_⟩
    intro atInsert bytes size fits' fresh' image
    obtain ⟨normalized, next, call, put, kept, valid⟩ :=
      SnapshotCapture.remember (s := s) fresh' fits' bytes image size now deadline
    exact ⟨normalized, call, next, put, kept, valid, ready x a r bytes image⟩

open entry.snapshot_capture

theorem noLive {s : Session} {p} (body : s.observed.body = .Parked p)
    (last : Std.U64) (ms : Std.I64) (gone : Bool) :
    request s = ok none ∧
    (parking.captured (B := SaveTurn.Bytes) (F := persist.ParkFile)
      ⟨last⟩ (.Ok none) ms (.Ok ()) gone) = ok (.Skip, ⟨last⟩) :=
  ⟨by simp [request, Session.live, body], rfl⟩

def Aborted (sys : os.Sys) (root : os.Path) (s : State) (fits : s.key.id.toByteArray.size ≤ Std.U32.max)
    (last : Std.U64) (ms : Std.I64) (e : Std.U64) (after : Recheck s.key) : Prop :=
  ∃ r : parking.Finish SaveTurn.Bytes persist.ParkFile,
    (do let gone ← after.terminal.gone
        parking.captured ⟨last⟩ (.Err e) ms (.Ok ()) gone) = ok (r, ⟨last⟩) ∧
    Parking.writes r = none ∧
    SaveTurn.completed r = (if after.state.terminal.gone then .remove else .warn ()) ∧
    SaveTurn.afterWrite sys root s.key fits r = ok (if after.state.terminal.gone then
      {sys with world := sys.world.issue (.removeTree (root ++ [s.key.id]))} else sys)

theorem abort (sys : os.Sys) (root : os.Path) (s : State) (fits : s.key.id.toByteArray.size ≤ Std.U32.max)
    (last : Std.U64) (ms : Std.I64) (e : Std.U64) (after : Recheck s.key) :
    Aborted sys root s fits last ms e after := by
  unfold Aborted
  rw [(Life.classify after.terminal).2.1, after.observed]
  simp only [bind_ok]
  cases gone : after.state.terminal.gone
  · exact ⟨.Warn none e, rfl, rfl, rfl, rfl⟩
  · exact ⟨.Remove none, rfl, rfl, rfl, SaveTurn.erase sys root s.key fits⟩

theorem rejected (sys : os.Sys) (root : os.Path) (x : Locked)
    (after : Recheck x.state.key) (ms : Std.I64) (last : Std.U64)
    (out : Bytes) (err : ghostty_vt.Error) (capacity : Std.Usize)
    (now deadline : Std.U64) (start : Nat) (ordered : start ≤ now.val)
    (expires : deadline.val = start + V2.SnapshotCapture.retryNs) :
    ∃ e, normalized (.Err err) out = ok (.Err e) ∧
      let call := encode x.source (.Err e) capacity now deadline
      match V2.SnapshotCapture.failure (now.val - start) (SnapshotCapture.problem err) with
      | none => call = ok (.Ok none)
      | some _ => call = ok (.Err e) ∧
          ∀ tag, Aborted sys root x.state x.fits last ms tag after := by
  obtain ⟨e, normalized, checked⟩ :=
    SnapshotCapture.failed x.source out err capacity now deadline start ordered expires
  refine ⟨e, normalized, ?_⟩
  dsimp only at checked ⊢
  cases h : V2.SnapshotCapture.failure (now.val - start) (SnapshotCapture.problem err) <;>
    rw [h] at checked
  · exact checked
  · exact ⟨checked.1, fun tag => abort sys root x.state x.fits last ms tag after⟩

namespace Example

def image (screen : Nat) (size : V2.Size.Dimensions) (bytes : List UInt8) :=
  screen = 15 ∧ size = ⟨100,24⟩ ∧ bytes = [255,0,42]

def bytes : Bytes := .from [255#u8, 0#u8, 42#u8] (by scalar_tac)

set_option maxHeartbeats 700000 in
theorem removed (io : os.Sys) :
    ∃ (x : Locked) (a : Attempt x) (next : Cache),
      let p := packet x a bytes
      recent.insert strEq ⟨[],0⟩ x.state.key.id x.source.revision bytes 3#usize = ok (bytes, next) ∧
      Issued image 15 x a bytes (StreamProof.history FrameExample.bytes FrameExample.markers) ∧
      p.key = ⟨"s", 88⟩ ∧ p.revision = 7 ∧ p.ordinal = 2 ∧ p.generation = 12 ∧
      p.file.session.cursor = ⟨13,4⟩ ∧ p.file.session.exit = some (.code 7) ∧
      p.file.session.label = "new" ∧ a.after.state.terminal.gone = true ∧
      x.state.schedule.started = some 10 ∧ a.after.state.lastGeneration = 12 ∧
      a.sys = io ∧ a.root = ["sessions"] ∧
      x.state.lastGeneration = 11 ∧ a.millis.val = 9 ∧ x.state.slot = V2.Lifecycle.standalone 88 ∧
      ∃ current : lifecycle.Session, current.id = x.state.key.id ∧ current.removed = false ∧
        Life.terminal current = x.state.terminal ∧ a.after.terminal = {current with removed := true} ∧
        a.after.state = {x.state with
          slot := V2.Lifecycle.vacant
          terminal := {x.state.terminal with removed := true}, lastGeneration := 12} := by
  obtain ⟨stream, r⟩ := FrameExample.history
  let live : entry.pages.Live := ⟨none, ⟨100#u16, 24#u16, "caption", "/"⟩, stream⟩
  let page : entry.pages.Session :=
    ⟨"s", "new", .new _, "/", .Keep, "created", some "ended", some (.Code 7#i32),
      16#usize, .new _, .Fixed, none, ⟨.new _, none⟩, none, .Live live⟩
  have cursor : Pages.coords page.body = ⟨13,4⟩ := Pages.history (l := live) r
  have valid : Pages.Valid page := by
    refine ⟨by change 7 ≤ Std.U32.max; scalar_tac, by change 1 ≤ Std.U32.max; scalar_tac, ?_, ?_⟩
    · intro l eq
      change entry.pages.Body.Live live = .Live l at eq
      cases eq
      obtain ⟨_, _, ring⟩ := historyBytes r
      change stream.ring.items.length ≤ _
      rw [ring, List.length_drop]
      have small : FrameExample.bytes.length = 13 := rfl
      scalar_tac
    · rw [cursor]
      scalar_tac
  let session := {Life.session stream (some ("ended", .Code 7#i32)) with id := "s", revision := 7#u64}
  let rows : statuscheck.Records := ⟨[],0#u64⟩
  let held : State :=
    ⟨⟨"s",88⟩, V2.Lifecycle.standalone 88, Life.terminal session, false,
      7, 11, V2.Parking.clean, "new", ProgramProof.table rows, 2⟩
  let turn : Turn := ⟨.force, false, held, held, rfl⟩
  let state := (beginTurn turn 10).2
  let x : Locked :=
    ⟨state, ⟨page,7#u64,""⟩, live, rfl, rfl, valid, by change 1 ≤ Std.U32.max; scalar_tac,
      rfl, rfl, rfl, rfl, rfl, rows, by simp [rows], rfl, ⟨⟨[],0⟩⟩, by simp⟩
  let t : TurnAt x :=
    ⟨10, 100, turn, ⟨session, 0#u64, 0#u64⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let later := {session with removed := true}
  let after : Recheck x.state.key :=
    ⟨{state with terminal := Life.terminal later, slot := V2.Lifecycle.vacant, lastGeneration := 12},
      later, rfl, rfl, rfl⟩
  let a : Attempt x := ⟨io, ["sessions"], "engine", "stamp", 9#i64, 11#u64, rfl,
    by scalar_tac, t, after, rfl, rfl⟩
  let q : Cache := ⟨[],0⟩
  have fresh : Sound x image 15 q := SnapshotCapture.empty image 15 x.shape x.source.observed.id x.source.revision
  obtain ⟨_, value, rest, get, _, _, act⟩ :=
    requested x a r fresh (RecentProof.empty ..) 1#u64 2#u64
  have absent := RecentProof.absent RecentProof.strings q x.state.key.id x.source.revision
    (by simp [q, List.findIdx?_nil])
  rw [absent] at get
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective get).symm
  have exactImage : image 15 x.shape (raw bytes) := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, next, insert, _, _, issue⟩ :=
    act.2 q bytes 3#usize (RecentProof.empty ..) fresh exactImage
  exact ⟨x, a, next, insert, issue, rfl, rfl, rfl, rfl, cursor, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, session, rfl, rfl, rfl, rfl, rfl⟩

end Example
end SaveCapture

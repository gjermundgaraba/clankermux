import RestartProof
import V2.Identity

open Aeneas Aeneas.Std Result restoring V2.Restart Restore.Example

namespace Restart.Example
noncomputable section

open V2.SaveCut SaveCapture

def key := "01234567-89ab-4cde-8012-3456789abcde"

def stamp := "1970-01-01T00:00:00.002Z"

def live (stream : entry.stream.Stream) : entry.pages.Live :=
  ⟨some 42#u32, ⟨81#u16, 24#u16, "abcé", "/tmp"⟩, stream⟩

def page (args : alloc.vec.Vec String) (stream : entry.stream.Stream) : entry.pages.Session := {
  id := key, label := "ab", argv := args, cwd := "/tmp", on_exit := .Keep,
  created_at := epoch, exited_at := none, exit := none, text_limit := 16#usize
  attached := .new _, size_policy := .Fixed, size_owner := none
  records := ⟨.new _, none⟩, commands := none
  body := .Live (live stream) }

def rows : statuscheck.Records :=
  ⟨[("a", ⟨"a", .Working, none, none, none, none, none, epoch, none⟩, 1#u64),
    ("b", ⟨"b", .Done, none, some "sh", none, none, none, epoch, some false⟩, 2#u64)], 2#u64⟩

def commands : Saved.history.Commands :=
  ⟨⟨[⟨1#u64, some 2#u64, some 5#u64, some 7#i32⟩], 1⟩⟩

def disk (args : alloc.vec.Vec String) : park.Loaded :=
  let f := (selected args).file
  let session := {f.session with
    id := key, offset := 13#u64, marker := 0#u64, pid := none, size := ⟨.Fixed, none⟩
    command := some ⟨1#u64, some 2#u64, some 5#u64, some 7#i32⟩}
  ⟨{f with session, parked_at := stamp}, [50]⟩

def dir : V2.Recovery.Directory :=
  ⟨some key, some [some [50]],
    fun _ => ⟨.regular, .regular, some ⟨3, Recovery.engine, key⟩⟩⟩

def device (io : os.Sys) : os.Sys :=
  {io with world := {}, existsDir := fun _ => true
           entries := [some ⟨["sessions", key, "1"], some 1#u64⟩,
                       some ⟨["sessions", key, "2"], some 2#u64⟩]}

def data : SnapshotCapture.Bytes := .from [120#u8] (by simp; scalar_tac)

def encoded (screen : Nat) (size : V2.Size.Dimensions) (bytes : List UInt8) :=
  screen = 15 ∧ size = ⟨81,24⟩ ∧ bytes = [120]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem restart (io : os.Sys) (args : alloc.vec.Vec String) (cfg : Config) :
    V2.Identity.v4 key ∧
    ∃ (x : Locked) (a : Attempt x) (f : persist.ParkFile) (after : os.Sys),
      let p := packet x a data
      Reachable (4096#usize) (4#usize) FrameExample.bytes [] x.live.stream ∧
      Issued encoded 15 x a data (StreamProof.history FrameExample.bytes []) ∧
      p.key = ⟨key,88⟩ ∧ x.state.slot = V2.Lifecycle.standalone 88 ∧
      x.source.observed = page args x.live.stream ∧ p.generation = 2 ∧ p.file.session.cursor = ⟨13,0⟩ ∧
      decoded (disk args).file = p.file ∧ Persist.file f = p.file ∧
      persist.write (device io) ["sessions"] f 2#u64 data.slice = ok (.Ok (), after) ∧
      Initial (disk args) dir cfg 1#u64 p.file := by
  obtain ⟨s, start⟩ := constructSuccess (4096#usize) (4#usize)
  obtain ⟨stream, written⟩ := appendSuccess (.start start) (Slice.from FrameExample.bytes (by simp [FrameExample.bytes]; scalar_tac))
    (by simp [FrameExample.bytes, UScalar.inBounds]) (by simp [FrameExample.bytes]; scalar_tac)
  have r : Reachable (4096#usize) (4#usize) FrameExample.bytes [] stream :=
    .append (.start start) written
  have cursor : Pages.coords (page args stream).body = ⟨13,0⟩ := Pages.history (l := live stream) r
  have validPage : Pages.Valid (page args stream) := by
    refine ⟨by change 5 ≤ Std.U32.max; scalar_tac, by change 4 ≤ Std.U32.max; scalar_tac, ?_, ?_⟩
    · intro l eq
      change entry.pages.Body.Live (live stream) = .Live l at eq
      cases eq
      obtain ⟨_, _, ring⟩ := historyBytes r
      change stream.ring.items.length ≤ _
      rw [ring, List.length_drop]
      have small : FrameExample.bytes.length = 13 := rfl
      scalar_tac
    · rw [cursor]; scalar_tac
  let session := {Life.session stream none with id := key, revision := 7#u64}
  let held : State :=
    ⟨⟨key,88⟩, V2.Lifecycle.standalone 88, Life.terminal session, false,
      7, 1, V2.Parking.clean, "ab", ProgramProof.table rows, 2⟩
  let turn : Turn := ⟨.force, false, held, held, rfl⟩
  let state := (beginTurn turn 10).2
  let x : Locked :=
    ⟨state, ⟨page args stream,7#u64,""⟩, live stream, rfl, rfl, validPage,
      by change 36 ≤ Std.U32.max; scalar_tac, rfl, rfl, rfl, rfl, rfl, rows,
      by change 2 ≤ Std.Usize.max; scalar_tac, rfl, commands, by change 1 ≤ Std.Usize.max; scalar_tac⟩
  let t : TurnAt x :=
    ⟨10, 100, turn, ⟨session, 0#u64, 0#u64⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let recheck : Recheck x.state.key :=
    ⟨{state with lastGeneration := 2}, session, rfl, rfl, rfl⟩
  let a : Attempt x := ⟨device io, ["sessions"], Recovery.engine, stamp, 2#i64, 1#u64, rfl,
    by scalar_tac, t, recheck, rfl, rfl⟩
  have issued : Issued encoded 15 x a data (StreamProof.history FrameExample.bytes []) :=
    ready x a r data ⟨rfl,rfl,rfl⟩
  have wf : Restore.WellFormed (disk args) := by
    obtain ⟨a,b,c,d,e⟩ := valid args
    exact ⟨a,b,c,d,e⟩
  have size : Recovery.Bounds dir := by simp [Recovery.Bounds, dir, Recovery.NamesFit]; scalar_tac
  have names : Recovery.Valid dir := by
    have fit : Recovery.Fits key := by unfold Recovery.Fits; change 36 ≤ Std.Usize.max; scalar_tac
    constructor
    · simpa [dir] using fit
    · intro n h eq; cases eq; exact ⟨by change 3 < 2^32; decide, fit⟩
  obtain ⟨_, f, n, _, file, number, _, _, _, _, write, report⟩ :=
    roundTrip issued rfl (disk args) wf dir size names cfg 1#u64
  have two : n = 2#u64 := by
    change n.val = 2 at number
    scalar_tac
  subst n
  have published : (SaveTurn.saved (device io) ["sessions"] f 2#u64 data.slice).outcome = .saved := rfl
  let p := packet x a data
  have readback : decoded (disk args).file = p.file := by
    change decoded (disk args).file = archive Recovery.engine stamp
      {Pages.full (page args stream) with id := key, label := "ab"} (ProgramProof.table rows)
      (commands.list.items.map History.view)
    simp only [decoded, disk, selected, archive, Pages.full, Restore.session, cursor]
    simp [rows, commands, page, live, V2.Program.all, ProgramProof.table, List.mergeSort_pair]
    simp only [Pages.title, Pages.pwd]
    repeat' constructor
  refine ⟨by decide +kernel, x, a, f, _, r, issued, rfl, rfl, rfl, rfl, cursor, readback, file, write, ?_⟩
  have retained : Retained dir [50] 2 p.file := by
    exact ⟨rfl, ⟨[[50]], rfl, by decide, by decide⟩, rfl, ⟨rfl, rfl⟩, rfl⟩
  let image := Persist.image (device io) f 2#u64 data.slice
  let read := fun path : os.Path =>
    if path = ["sessions",key,"2",V2.Persist.metadataName] then some image.metadata
    else if path = ["sessions",key,"2",V2.Persist.snapshotName] then some image.snapshot else none
  exact ((report (by rw [published]; rfl)).2.2 read (fun bytes => if bytes = image.metadata then some (disk args).file else none)
    retained rfl rfl (by simp; rfl) readback).2.2

end
end Restart.Example

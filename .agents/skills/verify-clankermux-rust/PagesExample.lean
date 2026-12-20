import PagesDispatch
import V2.PagesBudget
import V2.SessionJson

open Aeneas Aeneas.Std Result entry pages
namespace Pages.Example

def parked (key : String) : Session :=
  ⟨key, "", alloc.vec.Vec.new _, "/", .Keep, "", none, none, 2#usize,
    alloc.vec.Vec.new _, .Fixed, none, ⟨alloc.vec.Vec.new _, none⟩, none,
    .Parked ⟨80#u16, 24#u16, "aé", "/", 9#u64, 4#u64⟩⟩

def sample : Registry :=
  let z := 0#u64
  ⟨⟨⟨4098#u64, z, z, z, z, z, 2#u64, z, z, z, z, 3#u64, z, z, z, z⟩⟩,
    ⟨.from [("a", .Standalone (parked "a")), ("b", .Command none),
      ("c", .Command (some (parked "c")))] (by simp; scalar_tac)⟩, false, fun _ => [0#u8]⟩

def writer : Writer := ⟨⟨[], 0⟩⟩

theorem ready : Ready (fun _ => 1) sample none := by
  have ok (key : String) : Valid (parked key) := by
    constructor
    · change 3 ≤ Std.U32.max; scalar_tac
    · change 1 ≤ Std.U32.max; scalar_tac
    · intro l e; contradiction
    · change 9 ≤ Std.U64.max; scalar_tac
  constructor
  · intro t h
    change t ∈ [parked "a", parked "c"] at h
    simp at h
    rcases h with rfl | rfl <;> exact ok _
  · intro; rfl
  · change 4 ≤ Std.Usize.max; scalar_tac

theorem pageCut :
    ∃ p, dispatch sample writer 9#i64 (.List ⟨none⟩) = ok (.Ok (), trace writer [.Page 9#i64 p]) ∧
      page p = ⟨[listed (parked "a")], some "a"⟩ ∧
      (page p).sessions.map (fun s => (s.title, s.cursor, s.programStatus)) = [("a", ⟨9,4⟩, none)] ∧
      (model (fun _ => 1) sample (some "a")).sessions = [listed (parked "c")] := by
  obtain ⟨p, call, same⟩ := list ready writer 9#i64
  refine ⟨p, call, ?_⟩
  rw [same]
  have count : min sample.config.limits.page.val Std.Usize.max = 3 := by
    change min 3 Std.Usize.max = 3; scalar_tac
  have limit : min sample.config.limits.max_frame.val Std.Usize.max = 4098 := by
    change min 4098 Std.Usize.max = 4098; scalar_tac
  rw [model, model, count, limit]
  exact ⟨rfl, rfl, rfl⟩

theorem edit :
    let updated := {parked "a" with label := "é"}
    (∃ item, project item = listed updated ∧
      dispatch sample writer 3#i64 (.Label ⟨"a", "é"⟩) = ok (.Ok (), trace writer
        [.Edit updated true, .Emit (.SessionChanged item), .Reply 3#i64 item])) ∧
    (∃ msg, dispatch sample writer 4#i64 (.Label ⟨"b", "éx"⟩) =
      ok (.Err (.LimitExceeded, msg), writer)) ∧
    (∃ msg, dispatch sample writer 5#i64 (.Label ⟨"b", "é"⟩) =
      ok (.Err (.NoSuchSession, msg), writer)) := by
  have fits : "é".utf8ByteSize ≤ Std.Usize.max := by change 2 ≤ Std.Usize.max; scalar_tac
  have large : "éx".utf8ByteSize ≤ Std.Usize.max := by change 3 ≤ Std.Usize.max; scalar_tac
  have good := label ready.valid writer 3#i64 ⟨"a", "é"⟩ fits
  have over := label ready.valid writer 4#i64 ⟨"b", "éx"⟩ large
  have absent := label ready.valid writer 5#i64 ⟨"b", "é"⟩ fits
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨old, updated, item, eq, rfl, _, view, run⟩ := good
    change some (parked "a") = some old at eq
    obtain rfl := Option.some.inj eq
    exact ⟨item, view, run⟩
  · obtain ⟨code, msg, call, same⟩ := over
    cases code <;> first | exact ⟨msg, call⟩ | contradiction
  · obtain ⟨code, msg, call, same⟩ := absent
    cases code <;> first | exact ⟨msg, call⟩ | contradiction

open V2.Payload in
theorem parkedReply :
    ∃ p, dispatch sample writer 9#i64 (.List ⟨none⟩) = ok (.Ok (), trace writer [.Page 9#i64 p]) ∧
      replyObject 9 (pageObject sessionObject (page p)) =
        .obj [("id", .int 9), ("result", .obj [("sessions", .arr [
          .obj [("id", .str "a"), ("label", .str ""), ("status", .str "restored"),
            ("argv", .arr []), ("cwd", .str "/"), ("cols", .int 80), ("rows", .int 24),
            ("title", .str "a"), ("pwd", .str "/"), ("on_exit", .str "keep"),
            ("created_at", .str ""), ("offset", .int 9), ("marker", .int 4),
            ("attachments", .arr []), ("size", .obj [("policy", .str "fixed")])]]),
          ("next", .str "a")])] := by
  obtain ⟨p, sent, items, _⟩ := pageCut
  refine ⟨p, sent, ?_⟩
  rw [items]
  rfl

open V2.Payload in
theorem inspectedFields :
    let viewer : Attachment :=
      ⟨7#u64, ⟨"client", "3"⟩, false, some ⟨91#u16, 41#u16⟩, "opened", some "typed"⟩
    let status : proto.message.StatusRecord :=
      ⟨"build", .Error, some "test", some "runner", some "build failed", some "see log",
        some 65#u8, "reported", some false⟩
    let live : Live :=
      ⟨some 39#u32, ⟨81#u16, 24#u16, "job", "/src"⟩,
        ⟨⟨[], 0⟩, 95#u64, ⟨[], 0⟩, 4#u64, 0#usize, 0#usize⟩⟩
    let s : Session :=
      ⟨"a", "task", alloc.vec.Vec.new _, "/", .Remove, "created", none, none, 4#usize,
        alloc.vec.Vec.from [viewer] (by simp; scalar_tac), .Latest, some 7#u64,
        ⟨alloc.vec.Vec.from [status] (by simp; scalar_tac),
          some ⟨.Error, some "test", some "runner", some "see log", "build"⟩⟩,
        some ⟨1#u64, some 9#u64, some 83#u64, some 2#i32⟩, .Live live⟩
    let r := {sample with state := ⟨.from [("a", .Standalone s)] (by simp; scalar_tac)⟩}
    ∃ item, dispatch r writer 6#i64 (.Inspect ⟨"a"⟩) = ok (.Ok (), trace writer [.Reply 6#i64 item]) ∧
      sessionObject (project item) = .obj [
        ("id", .str "a"), ("label", .str "task"), ("status", .str "running"), ("argv", .arr []),
        ("cwd", .str "/"), ("pid", .int 39), ("cols", .int 81), ("rows", .int 24),
        ("title", .str "job"), ("pwd", .str "/src"), ("on_exit", .str "remove"),
        ("created_at", .str "created"), ("offset", .int 95), ("marker", .int 4),
        ("attachments", .arr [.obj [("channel", .int 7),
          ("client", .obj [("name", .str "client"), ("version", .str "3")]), ("read_only", .bool false),
          ("viewport", .obj [("cols", .int 91), ("rows", .int 41)]),
          ("since", .str "opened"), ("last_input", .str "typed")]]),
        ("command", .obj [("start", .int 1), ("output", .int 9), ("end", .int 83), ("exit", .int 2)]),
        ("program_status", .arr [.obj [("id", .str "build"), ("state", .str "error"),
          ("kind", .str "test"), ("app", .str "runner"), ("title", .str "build failed"),
          ("msg", .str "see log"), ("progress", .int 65), ("updated_at", .str "reported"),
          ("seen", .bool false)]]),
        ("attention", .obj [("state", .str "error"), ("kind", .str "test"), ("app", .str "runner"),
          ("msg", .str "see log"), ("record", .str "build")]),
        ("size", .obj [("policy", .str "latest"), ("owner", .int 7)])] := by
  intro viewer status live s r
  have valid : ValidRows r.state := by
    intro t mem
    change t ∈ [s] at mem
    obtain rfl := List.mem_singleton.mp mem
    constructor
    · change 3 ≤ Std.U32.max; scalar_tac
    · change 4 ≤ Std.U32.max; scalar_tac
    · intro l eq
      change pages.Body.Live live = pages.Body.Live l at eq
      cases eq
      change 0 ≤ Std.Usize.max; scalar_tac
    · change 95 ≤ Std.U64.max; scalar_tac
  obtain ⟨item, sent, model⟩ := inspect valid writer 6#i64 "a"
  refine ⟨item, sent, ?_⟩
  rw [model]
  simp [full, s, live, viewer, status, command, alloc.vec.Vec.from_val]
  rfl

open V2.Payload
open V2.Pages (encoded DefaultItem)

def standard : Registry :=
  { sample with
    config := ⟨{sample.config.limits with page := 32#u64, max_frame := 1048576#u64}⟩
    state := ⟨.from [("a", .Standalone (parked "a"))] (by simp; scalar_tac)⟩
    codec := fun s => (sessionObject (project s)).compact.toByteArray.data.toList.map (fun b => ⟨b.toBitVec⟩) }

theorem defaultReplies :
    let j : journal.Registry := ⟨⟨standard.config.limits⟩, "live"⟩
    let w : journal.Writer := ⟨1#u64, ⟨[], 0⟩, ⟨[], 0⟩⟩
    let empty : Journal.Subscribers := .from [] (by simp)
    ∃ (s : journal.State) (p : proto.message.Page) (o l : Std.U64),
      journal.init = ok s ∧ page p = ⟨[listed (parked "a")], none⟩ ∧
      dispatch standard writer 9#i64 (.List ⟨none⟩) = ok (.Ok (), trace writer [.Page 9#i64 p]) ∧
      Journal.serves j s [] w 9#i64 ⟨none, none⟩ false p empty o l .page ∧
      (replyObject 9 (pageObject sessionObject (page p))).bytes ≤ V2.Limits.defaults.maxFrame ∧
      (replyObject 9 (subscribedObject sessionObject ⟨o.val, l.val⟩ (.inl (page p)))).bytes ≤
        V2.Limits.defaults.maxFrame := by
  intro j w empty
  have bytes : encoded sessionObject (listed (parked "a")) = 201 := by
    simp [encoded, listed, full, parked, V2.Session.view, sessionObject, optionalField, sizeObject,
      alloc.vec.Vec.from_val, alloc.vec.Vec.new, V2.Json.bytes, V2.Json.compact]
    decide +kernel
  have prep : Ready (encoded sessionObject) standard none := by
    refine ⟨?_, ?_, ?_⟩
    · intro t h
      change t ∈ [parked "a"] at h
      obtain rfl := List.mem_singleton.mp h
      exact ready.valid _ (show parked "a" ∈ [parked "a", parked "c"] by simp)
    · intro s
      simp [standard, encoded, V2.Json.bytes]
    · change encoded sessionObject (listed (parked "a")) + 1 + 0 ≤ Std.Usize.max
      rw [bytes]; scalar_tac
  have result : model (encoded sessionObject) standard none = ⟨[listed (parked "a")], none⟩ := by
    have count : min standard.config.limits.page.val Std.Usize.max = 32 := by
      change min 32 Std.Usize.max = 32; scalar_tac
    rw [model, count]
    rfl
  have items : ∀ s ∈ V2.Pages.candidates (rows standard.state) none, DefaultItem sessionObject s := by
    intro s h
    change s ∈ [listed (parked "a")] at h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try decide +kernel
    rw [bytes]
    exact Nat.le_trans (by decide : 201 ≤ 393216) (Nat.le_add_left _ _)
  obtain ⟨s, start, valid⟩ := Journal.initial j.config.limits
  have room : empty.val.length < Std.Usize.max := by change 0 < Std.Usize.max; scalar_tac
  obtain ⟨p, listing, fitsList⟩ :=
    defaultList prep rfl rfl writer 9#i64 (by rw [result]; constructor <;> simp; decide) items
  obtain ⟨q, o, l, picked, served, fitsSub⟩ :=
    defaultSubscribe prep rfl rfl (j := j) rfl valid (by simp; scalar_tac) w 9#i64 false empty room
      (by rw [result, (Journal.refinesCut valid).1]; constructor <;> simp <;> decide) items
  have same := listing
  simp [dispatch, Registry.reply_page, Guard.lock, core.option.Option.unwrap, picked, Writer.reply_page,
    alloc.collections.vec_deque.VecDeque.push_back, trace] at same
  obtain rfl := same
  obtain ⟨u, chosen, view⟩ := pageOf prep
  simp [picked] at chosen
  obtain rfl := chosen
  exact ⟨_, _, _, _, start, view.trans result, listing, served, fitsList, fitsSub⟩

end Pages.Example

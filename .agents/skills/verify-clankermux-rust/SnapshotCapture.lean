import StreamProof
import RecentProof
import PagesObservation
import V2.SnapshotCapture

open Aeneas Aeneas.Std Result entry.snapshot_capture
open RecentProof (Fits strEq)

namespace SnapshotCapture

abbrev Bytes := alloc.vec.Vec Std.U8
abbrev Cache := RecentProof.Queue String Bytes
abbrev Taken := Bytes × entry.proto.message.StreamCursor × entry.proto.message.Session

def raw (bytes : Bytes) := bytes.val.map StreamProof.byte

def observe (result : Taken) : V2.SnapshotCapture.Cut :=
  let (bytes, cursor, v) := result
  ⟨raw bytes, StreamProof.cursor cursor, Pages.project v⟩

theorem live {s : Session} {l : entry.pages.Live} (body : s.observed.body = .Live l)
    (valid : Pages.Valid s.observed) {c k xs ms} (r : Reachable c k xs ms l.stream)
    (bytes : Bytes) :
    let h := StreamProof.history xs ms
    request s = ok (some (s.observed.id, s.revision)) ∧
    ∃ t, take s bytes = ok t ∧
      observe t = V2.SnapshotCapture.capture (Pages.full s.observed) (raw bytes) ∧
      h.Genuine (observe t).cursor := by
  obtain ⟨pos, get, atEnd⟩ := Pages.cursor s.observed valid
  obtain ⟨session, call, projected⟩ := Pages.session s.observed valid false
  change StreamProof.cursor pos = _ at atEnd
  refine ⟨by simp [request, Session.live, body], (bytes, pos, session),
    by simp [take, get, call], ?_, ?_⟩
  · exact congrArg₂ (V2.SnapshotCapture.Cut.mk (raw bytes)) atEnd projected
  · change (StreamProof.history xs ms).Genuine (StreamProof.cursor pos)
    rw [atEnd, body, Pages.history r]
    exact StreamProof.genuine.mpr (Reconnect.endReady r).toAligned

theorem reset (t : Task) : t.reset = ok ⟨false, none⟩ := by
  simp [Task.reset]

theorem route (s : Session) :
    match s.observed.body with
    | .Live l => Session.live s.observed = ok (some l) ∧ path s = ok none
    | .Parked _ => Session.live s.observed = ok none ∧ path s = ok (some s.snapshot_path) := by
  cases b : s.observed.body <;> simp [Session.live, Session.parked, b, path, core.option.Option.map,
    path.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ParkedString.call_once,
    alloc.string.String.Insts.CoreCloneClone.clone]

theorem unreadable (t : Task) (s : Session) (message : String) (later : Option V2.Session) :
    t.read_park s (.Err message) = ok (.Err .Internal, t) ∧
    t.read_park s (.Ok (.Err message)) = ok (.Err .Internal, t) ∧
    V2.SnapshotCapture.park none later = .error .internal := by
  simp [V2.SnapshotCapture.park, Task.read_park, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    Task.read_park.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringErrorCode.call_once,
    Task.read_park.closure_2.Insts.CoreOpsFunctionFnOnceTupleStringErrorCode.call_once,
    Task.read_park.closure.Insts.CoreOpsFunctionFnTupleStringErrorCode.call]

theorem noLive {s : Session} {p} (body : s.observed.body = .Parked p)
    (encodes screen since age) (ordered : since ≤ age) :
    request s = ok none ∧ finish (.Ok none) = ok (.Err .Internal) ∧
      V2.SnapshotCapture.Run encodes s.observed.id since
        [⟨age, screen, Pages.full s.observed, .error .noLiveSession⟩] (.error .internal) := by
  refine ⟨by simp [request, Session.live, body], ?_, .reject ordered rfl rfl⟩
  simp [finish, finish.closure.Insts.CoreOpsFunctionFnTupleStringErrorCode.call,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from]

theorem changed (t : Task) {s : Session} {l} (body : s.observed.body = .Live l) (bytes : Bytes) :
    t.read_park s (.Ok (.Ok bytes)) = ok (.Err .Internal, { t with done := true }) ∧
    V2.SnapshotCapture.park (some (raw bytes)) none = .error .internal := by
  simp [V2.SnapshotCapture.park, Task.read_park, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    Session.parked, body,
    Task.read_park.closure.Insts.CoreOpsFunctionFnTupleStringErrorCode.call,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from]

theorem parked (t : Task) {s : Session} {p} (body : s.observed.body = .Parked p)
    (valid : Pages.Valid s.observed) (bytes : Bytes) :
    ∃ result, t.read_park s (.Ok (.Ok bytes)) = ok (.Ok result, { t with done := true }) ∧
      V2.SnapshotCapture.park (some (raw bytes)) (some (Pages.full s.observed)) =
        .success (observe result) := by
  obtain ⟨pos, get, atEnd⟩ := Pages.cursor s.observed valid
  obtain ⟨session, call, projected⟩ := Pages.session s.observed valid false
  refine ⟨(bytes, pos, session), ?_, ?_⟩
  · simp [Task.read_park, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Session.parked, body, get, call, alloc.sync.Arc.new]
  · exact congrArg V2.SnapshotCapture.Outcome.success
      (congrArg₂ (V2.SnapshotCapture.Cut.mk (raw bytes)) atEnd projected).symm

def problem : ghostty_vt.Error → V2.SnapshotCapture.Problem
  | .InvalidValue | .LimitExceeded => .trackingExceeded
  | _ => .engineFailure

def reported : entry.proto.message.ErrorCode → Option V2.ErrorCode
  | .LimitExceeded => some .limitExceeded
  | .Internal => some .internal
  | _ => none

theorem limits (l : entry.proto.limits.Limits) :
    ∃ scrollback continuation, settings l = ok (scrollback, continuation) ∧
      scrollback.val = V2.cap l.scrollback.val Std.Usize.max ∧
      continuation.val = V2.cap l.continuation.val Std.Usize.max := by
  obtain ⟨a, getA, countA⟩ := capV2 l.scrollback
  obtain ⟨b, getB, countB⟩ := capV2 l.continuation
  exact ⟨a, b, by simp [settings, getA, getB], countA, countB⟩

theorem deadline :
    retry_window = ok V2.SnapshotCapture.retryNs := by
  rfl

theorem failed (s : Session) (out : Bytes) (err : ghostty_vt.Error) (size : Std.Usize)
    (now deadline : Std.U64) (start : Nat) (afterStart : start ≤ now.val)
    (expires : deadline.val = start + V2.SnapshotCapture.retryNs) :
    ∃ converted, normalized (.Err err) out = ok (.Err converted) ∧
    let call := encode s (.Err converted) size now deadline
    match V2.SnapshotCapture.failure (now.val - start) (problem err) with
    | none => call = ok (.Ok none)
    | some code => call = ok (.Err converted) ∧ ∃ c, finish (.Err converted) = ok (.Err c) ∧ reported c = some code := by
  cases err <;> simp [normalized, encode, problem, V2.SnapshotCapture.failure, finish, reported]
  all_goals by_cases lt : now.val - start < V2.SnapshotCapture.retryNs <;> simp [lt] <;> omega

theorem initial (observed : entry.pages.Session) (file : String) :
    Session.initial observed file = ok ⟨observed, 0#u64, file⟩ := by
  simp [Session.initial]

theorem revisions (s : Session) (room : UScalar.inBounds .U64 (s.revision.val + 1)) :
    ∃ n : Std.U64, n.val = s.revision.val + 1 ∧
      let advanced := ok { s with revision := n }
      s.output = advanced ∧ s.resize_to = advanced ∧ s.set_profile = advanced ∧ s.end = advanced := by
  obtain ⟨n, add, count⟩ := checkedSum s.revision (1#u64) room rfl
  exact ⟨n, count, by simp only [Session.output, Session.resize_to, Session.set_profile, Session.end,
    add, bind_ok, and_self]⟩

def Fresh (encodes : V2.SnapshotCapture.Encodes) (screen : Nat)
    (dim : V2.Size.Dimensions) (id : String) (rev : Std.U64) (q : Cache) : Prop :=
  ∀ e ∈ q.items, e.key = id →
    e.revision.val ≤ rev.val ∧ (e.revision = rev → encodes screen dim (raw e.value))

theorem empty (encodes screen dim id rev) :
    Fresh encodes screen dim id rev ⟨[], 0⟩ := by
  simp [Fresh]

theorem discard {encodes screen dim id rev q}
    (fresh : Fresh encodes screen dim id rev q)
    (rest : Cache) (removed : rest.items ⊆ q.items) :
    Fresh encodes screen dim id rev rest :=
  fun e mem => fresh e (removed mem)

theorem invalidate {encodes screen dim s q}
    (fresh : Fresh encodes screen dim (Session.observed s).id s.revision q)
    (room : UScalar.inBounds .U64 (s.revision.val + 1)) (other : Nat) (size : V2.Size.Dimensions)
    (fits : Fits q) :
    ∃ n, s.output = ok { s with revision := n } ∧ s.resize_to = ok { s with revision := n } ∧
      s.set_profile = ok { s with revision := n } ∧ s.end = ok { s with revision := n } ∧
      Fresh encodes other size s.observed.id n q ∧ ∃ rest, recent.get strEq q s.observed.id n = ok (none, rest) ∧
        Fits rest ∧ Fresh encodes other size s.observed.id n rest := by
  obtain ⟨n, count, write, resize, profile, finish⟩ := revisions s room
  have old : ∀ e ∈ q.items, e.key = s.observed.id → e.revision.val < n.val := by
    intro e mem same
    have := (fresh e mem same).1
    omega
  have stale : Fresh encodes other size s.observed.id n q := by
    intro e mem same
    have lt := old e mem same
    exact ⟨lt.le, fun eq => False.elim (lt.ne (congrArg UScalar.val eq))⟩
  refine ⟨n, write, resize, profile, finish, stale, ?_⟩
  obtain ⟨value, rest, get, sublist, _, found⟩ := RecentProof.query RecentProof.strings q s.observed.id n fits
  have bound := RecentProof.sub (p := rest) fits sublist
  have subset := sublist.subset
  cases value with
  | none => exact ⟨rest, get, bound, discard stale rest subset⟩
  | some bytes =>
    obtain ⟨_, e, mem, same, eq, _⟩ := found bytes rfl
    exact False.elim ((old e mem same).ne (congrArg UScalar.val eq))

theorem remember {encodes screen dim s q} (fresh : Fresh encodes screen dim (Session.observed s).id s.revision q)
    (fits : Fits q) (bytes : Bytes) (image : encodes screen dim (raw bytes)) (size : Std.Usize)
    (now deadline : Std.U64) :
    normalized (.Ok ()) bytes = ok (.Ok bytes) ∧
    ∃ next, encode s (.Ok bytes) size now deadline = ok (.Ok (some (s.observed.id, s.revision, bytes, size))) ∧
      recent.insert strEq q s.observed.id s.revision bytes size = ok (bytes, next) ∧
      Fits next ∧ Fresh encodes screen dim s.observed.id s.revision next := by
  obtain ⟨next, put, bound, subset, _⟩ := RecentProof.publish RecentProof.strings q s.observed.id s.revision bytes size fits
  refine ⟨rfl, next, by simp [encode, alloc.string.String.Insts.CoreCloneClone.clone], put, bound, ?_⟩
  intro e mem same
  rcases List.mem_append.mp (subset mem) with seen | added
  · exact fresh e seen same
  · obtain rfl := List.mem_singleton.mp added
    exact ⟨le_rfl, fun _ => image⟩

theorem success {s : Session} {l : entry.pages.Live} (body : s.observed.body = .Live l)
    {c k xs ms} (r : Reachable c k xs ms l.stream) (valid : Pages.Valid s.observed)
    {encodes : V2.SnapshotCapture.Encodes} {screen : Nat} (bytes : Bytes)
    (image : encodes screen ⟨(Pages.full s.observed).cols, (Pages.full s.observed).rows⟩ (raw bytes))
    {since age : Nat} (ordered : since ≤ age) :
    let h := StreamProof.history xs ms
    let view := Pages.full s.observed
    ∃ t, take s bytes = ok t ∧ cache_hit s (some bytes) = ok (.Ok (some t)) ∧
      after_insert s bytes = ok (.Ok (some t)) ∧ finish (.Ok (some t)) = ok (.Ok t) ∧
      V2.SnapshotCapture.Run encodes s.observed.id since
        [⟨age, screen, view, .ok (raw bytes)⟩] (.success (observe t)) ∧
      V2.SnapshotCapture.Coherent encodes screen view (observe t) ∧ h.Genuine (observe t).cursor := by
  obtain ⟨_, t, call, projected, genuine⟩ := live body valid r bytes
  refine ⟨t, call, by simp [cache_hit, call], by simp [after_insert, call], by simp [finish], ?_, ?_, genuine⟩
  · rw [projected]
    exact .success ordered rfl (by simp [Pages.full, body, V2.Status.ofObservation]; split <;> simp) image
  · rw [projected]
    exact V2.SnapshotCapture.coherent image

theorem otherSession {encodes screen dim id rev q} (fresh : Fresh encodes screen dim id rev q)
    (fits : Fits q) (s : Session) (other : s.observed.id ≠ id) (bytes : Bytes) (size : Std.Usize) :
    ∃ next, recent.insert strEq q s.observed.id s.revision bytes size = ok (bytes, next) ∧
      Fits next ∧ Fresh encodes screen dim id rev next := by
  obtain ⟨next, put, bound, subset, _⟩ := RecentProof.publish RecentProof.strings q s.observed.id s.revision bytes size fits
  refine ⟨next, put, bound, ?_⟩
  intro e mem same
  rcases List.mem_append.mp (subset mem) with seen | added
  · exact fresh e seen same
  · obtain rfl := List.mem_singleton.mp added
    exact False.elim (other same)

private def sample : Bytes := .from [255#u8, 0#u8, 42#u8] (by scalar_tac)

private def exampleSession (stream : entry.stream.Stream) : Session :=
  ⟨⟨"a", "label", alloc.vec.Vec.new _, "/", .Keep, "created", some "ended",
      some (.Code 7#i32), 16#usize, alloc.vec.Vec.new _, .Fixed, none,
      ⟨alloc.vec.Vec.new _, none⟩, none, .Live ⟨none, ⟨100#u16, 24#u16, "caption", "/"⟩, stream⟩⟩,
    7#u64, ""⟩

theorem witness :
    ∃ stream cache t stale, Reachable (8#usize) (4#usize) FrameExample.bytes FrameExample.markers stream ∧
      let s := exampleSession stream
      recent.insert strEq ⟨[], 0⟩ s.observed.id s.revision sample (3#usize) = ok (sample, cache) ∧
      recent.get strEq cache "b" s.revision = ok (none, cache) ∧
      recent.get strEq cache "a" s.revision = ok (some sample, cache) ∧
      recent.get strEq cache "a" (8#u64) = ok (none, stale) ∧ stale.items = [] ∧
      take s sample = ok t ∧
      (observe t).bytes = [255, 0, 42] ∧ (observe t).cursor = ⟨13, 4⟩ ∧
      (observe t).session = (Pages.full s.observed).view false ∧
      (observe t).session.status = .exited ∧ (observe t).session.exit = some (.code 7) ∧
      (observe t).session.cols = 100 ∧ (observe t).session.rows = 24 ∧
      (observe t).session.label = "label" ∧ (observe t).session.programStatus = none := by
  obtain ⟨stream, r⟩ := FrameExample.history
  let l : entry.pages.Live := ⟨none, ⟨100#u16, 24#u16, "caption", "/"⟩, stream⟩
  let s := exampleSession stream
  have atEnd : Pages.coords s.observed.body = ⟨13, 4⟩ := Pages.history (l := l) r
  have valid : Pages.Valid s.observed := by
    refine ⟨by change 7 ≤ Std.U32.max; scalar_tac, by change 1 ≤ Std.U32.max; scalar_tac, ?_, ?_⟩
    · intro live eq
      change entry.pages.Body.Live l = .Live live at eq
      cases eq
      obtain ⟨_, _, ring⟩ := historyBytes r
      change stream.ring.items.length ≤ _
      rw [ring, List.length_drop]
      have small : FrameExample.bytes.length = 13 := rfl
      scalar_tac
    · rw [atEnd]
      scalar_tac

  obtain ⟨cache, put, bound, _, rows⟩ :=
    RecentProof.publish RecentProof.strings ⟨[],0⟩ "a" (7#u64) sample (3#usize)
      (RecentProof.empty ..)
  have size : cache.items.map RecentProof.view = [⟨"a", 7, sample, 3⟩] := by
    simpa [V2.Recent.insert, V2.Recent.suffix] using rows
  have exactRows : cache.items = [⟨"a", 7#u64, sample, 3#usize⟩] := by
    obtain ⟨e, eq, projection⟩ := List.map_eq_singleton_iff.mp size
    rcases e with ⟨k, r, b, n⟩
    simp [RecentProof.view] at projection
    obtain ⟨rfl, good, rfl, fits⟩ := projection
    rw [eq, show r = 7#u64 from UScalar.eq_of_val_eq good, show n = 3#usize from UScalar.eq_of_val_eq fits]
  have room : cache.items.length ≤ Std.Usize.max := by rw [exactRows]; simp; scalar_tac
  have get := fun rev => RecentProof.lookup RecentProof.strings cache "a" rev room (i := 0)
    (by simp [exactRows, List.findIdx?_cons])
  obtain ⟨e, _, _, index, same⟩ := get (7#u64)
  obtain ⟨f, _, _, index', changed⟩ := get (8#u64)
  simp [exactRows] at index index'
  subst e f
  obtain ⟨_, t, call, seen, _⟩ := live (s := s) (l := l) rfl valid r sample
  refine ⟨stream, cache, t, { cache with items := cache.items.eraseIdx 0 }, r, put,
    RecentProof.absent RecentProof.strings cache "b" _ (by simp [exactRows, List.findIdx?_cons]),
    ?_, ?_, by simp [exactRows], call, ?_⟩
  · simpa [s, exampleSession] using same
  · simpa using changed
  · rw [seen]
    exact ⟨rfl, atEnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem requested {s : Session} {l : entry.pages.Live} (body : s.observed.body = .Live l)
    {c k xs ms} (r : Reachable c k xs ms l.stream)
    (valid : Pages.Valid s.observed)
    {encodes screen q}
    (fresh : Fresh encodes screen ⟨(Pages.full s.observed).cols, (Pages.full s.observed).rows⟩
      s.observed.id s.revision q) (fits : Fits q)
    (now deadline : Std.U64) (start since : Nat) (ordered : start + since ≤ now.val) :
    let view := Pages.full s.observed
    let shape := V2.Size.Dimensions.mk view.cols view.rows
    let h := StreamProof.history xs ms
    request s = ok (some (s.observed.id, s.revision)) ∧
    ∃ cached rest, recent.get strEq q s.observed.id s.revision = ok (cached, rest) ∧
      Fits rest ∧ Fresh encodes screen shape s.observed.id s.revision rest ∧
      match cached with
      | some bytes => rest = q ∧ ∃ t, cache_hit s (some bytes) = ok (.Ok (some t)) ∧ finish (.Ok (some t)) = ok (.Ok t) ∧
          V2.SnapshotCapture.Run encodes s.observed.id since
            [⟨now.val - start, screen, view, .ok (raw bytes)⟩] (.success (observe t)) ∧
          V2.SnapshotCapture.Coherent encodes screen view (observe t) ∧ h.Genuine (observe t).cursor
      | none =>
        cache_hit s none = ok (.Ok none) ∧
        ∀ (q' : Cache) (bytes : Bytes) (capacity : Std.Usize),
          Fits q' → Fresh encodes screen shape s.observed.id s.revision q' →
          encodes screen shape (raw bytes) →
          normalized (.Ok ()) bytes = ok (.Ok bytes) ∧
          encode s (.Ok bytes) capacity now deadline =
            ok (.Ok (some (s.observed.id, s.revision, bytes, capacity))) ∧
          ∃ next t, recent.insert strEq q' s.observed.id s.revision bytes capacity = ok (bytes, next) ∧
            Fits next ∧ Fresh encodes screen shape s.observed.id s.revision next ∧
            after_insert s bytes = ok (.Ok (some t)) ∧ finish (.Ok (some t)) = ok (.Ok t) ∧
            V2.SnapshotCapture.Run encodes s.observed.id since
              [⟨now.val - start, screen, view, .ok (raw bytes)⟩] (.success (observe t)) ∧
            V2.SnapshotCapture.Coherent encodes screen view (observe t) ∧ h.Genuine (observe t).cursor := by
  intro view shape h
  obtain ⟨value, rest, get, sublist, _, hit⟩ := RecentProof.query RecentProof.strings q s.observed.id s.revision fits
  have bound := RecentProof.sub (p := rest) fits sublist
  have subset := sublist.subset
  have kept := discard fresh rest subset
  refine ⟨(live body valid r (alloc.vec.Vec.new _)).1, value, rest, get, bound, kept, ?_⟩
  cases value with
  | some bytes =>
    obtain ⟨eq, e, mem, same, revision, rfl⟩ := hit bytes rfl
    obtain ⟨t, _, delivered, _, rest⟩ :=
      success body r valid e.value ((fresh e mem same).2 revision) (since := since) (age := now.val - start) (by omega)
    exact ⟨eq, t, delivered, rest⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro atInsert bytes capacity fits' fresh' image
    obtain ⟨classified, next, call, insert, bounded, after⟩ :=
      remember fresh' fits' bytes image capacity now deadline
    obtain ⟨t, _, _, delivered, outcome⟩ :=
      success body r valid bytes image (since := since) (age := now.val - start) (by omega)
    exact ⟨classified, call, next, t, insert, bounded, after, delivered, outcome⟩

theorem onFailure (s : Session) (out : Bytes) (err : ghostty_vt.Error) (capacity : Std.Usize)
    (now deadline : Std.U64) (start since : Nat) (ordered : start + since ≤ now.val)
    (expires : deadline.val = start + V2.SnapshotCapture.retryNs)
    (encodes : V2.SnapshotCapture.Encodes) (screen : Nat) :
    let age := now.val - start
    let problem := problem err
    let a : V2.SnapshotCapture.Attempt := ⟨age, screen, Pages.full s.observed, .error problem⟩
    let run := V2.SnapshotCapture.Run encodes s.observed.id
    ∃ converted, normalized (.Err err) out = ok (.Err converted) ∧
    let actual := encode s (.Err converted) capacity now deadline
    (actual = ok (.Ok none) ∧ ∀ later out, run age later out → run since (a :: later) out) ∨
      (actual = ok (.Err converted) ∧ ∃ c code, finish (.Err converted) = ok (.Err c) ∧
        reported c = some code ∧ run since [a] (.error code)) := by
  intro age issue a run
  have order : since ≤ age := by unfold age; omega
  obtain ⟨converted, classified, h⟩ := failed s out err capacity now deadline start (by omega) expires
  refine ⟨converted, classified, ?_⟩
  intro call
  dsimp only at h
  cases reason : V2.SnapshotCapture.failure age issue with
  | none =>
    unfold age issue at reason
    rw [reason] at h
    exact .inl ⟨h, fun _ _ rest => .wake order rfl reason rest⟩
  | some code =>
    unfold age issue at reason
    rw [reason] at h
    obtain ⟨r, c, actual, agree⟩ := h
    exact .inr ⟨r, c, code, actual, agree, .reject order rfl reason⟩

end SnapshotCapture

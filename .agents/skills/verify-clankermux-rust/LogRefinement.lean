import V2.Log
import Follow
import StreamProof
open Aeneas Aeneas.Std Result logcheck logcheck.proto.message

namespace Follow

def byte (b : Std.U8) : UInt8 := StreamProof.byte b

def status : proto.message.Exit → V2.Exit
  | .Code code => .code code.val
  | .Signal sig => .signal sig

def toStream : logcheck.proto.message.Exit → entry.proto.message.Exit
  | .Code code => .Code code
  | .Signal sig => .Signal sig

theorem sharedExit (e : logcheck.proto.message.Exit) :
    StreamProof.exit (toStream e) = status e ∧
    ∃ next, logcheck.proto.message.Exit.Insts.CoreCloneClone.clone e = ok next ∧
      entry.proto.message.Exit.Insts.CoreCloneClone.clone (toStream e) = ok (toStream next) := by
  exact ⟨by cases e <;> rfl, e, Follow.exitCopies e, _root_.exitCopies (toStream e)⟩

def completion (c : Completion) : V2.Log.Completion :=
  ⟨status c.exit, c.offset.val, c.incomplete, c.unsaved⟩

def file : std.path.Path → V2.Log.File
  | .Err _ => .unavailable
  | .Ok ⟨.Err _, _, _⟩ => .statFailed
  | .Ok ⟨.Ok len, bytes, d⟩ => .opened len.val (if d.isSome then none else some (bytes.map byte))

def error : proto.message.ErrorCode → Option V2.ErrorCode
  | .InvalidRequest => some .invalidRequest
  | .Internal => some .internal
  | .NoSuchSession => some .noSuchSession
  | _ => none

def matchesProgress (p : Progress) (q : V2.Log.Progress) : Prop :=
  p.exit.map status = q.exit ∧
  p.data.toList.map Char.toNat = q.data.map UInt8.toNat ∧
  p.start_offset.val = q.startOffset ∧ p.next_offset.val = q.nextOffset ∧
  p.incomplete = q.incomplete ∧ p.unsaved = q.unsaved

def agrees (actual : Result (core.result.Result Progress (ErrorCode × String)))
    (expected : Except V2.ErrorCode V2.Log.Progress) : Prop :=
  match expected with
  | .ok q => ∃ p, actual = ok (.Ok p) ∧ matchesProgress p q
  | .error f => ∃ e msg, actual = ok (.Err (e, msg)) ∧ error e = some f

theorem noData (c : Option Completion) (after : Std.U64) :
    matchesProgress (unavailable c after) (V2.Log.lost (c.map completion) after.val) := by
  cases c <;> simp [matchesProgress, unavailable, V2.Log.lost, completion]

theorem byteValue (b : Std.U8) : (byte b).toNat = b.val := rfl

theorem data (c : Option Completion) (start stop : Std.U64) (bytes : List Std.U8) :
    matchesProgress (delivered c start stop bytes)
      ⟨(c.map completion).map (·.exit), ((bytes.map byte).take stop.val).drop start.val,
       start.val, stop.val, (c.map completion).any (·.incomplete), (c.map completion).any (·.unsaved)⟩ := by
  cases c <;> simp [matchesProgress, delivered, payloadBytes, completion, ← List.map_take,
    ← List.map_drop, List.map_map, Function.comp_def, byteValue]

theorem result (id : Str) (c : Option Completion) (after cap : Std.U64)
    (path : std.path.Path) (valid : V2.Log.validLimit cap.val) :
    agrees (progress path id c after cap)
      (V2.Log.progress (c.map completion) (file path) after.val cap.val) := by
  cases path with
  | Err err => exact ⟨_, missing id c after cap err, noData c after⟩
  | Ok f =>
    obtain ⟨stat, bytes, damage⟩ := f
    cases stat with
    | Err err => exact ⟨_, _, metadata id c after cap err bytes damage, rfl⟩
    | Ok len =>
      have cut : ((c.map completion).map (·.offset)).getD len.val = (limit c len).val := by
        cases c <;> rfl
      simp only [file, V2.Log.progress, cut]
      by_cases beyond : (limit c len).val < after.val
      · rw [ite_eq_left beyond]
        obtain ⟨_, failure⟩ := past id c after cap len bytes damage beyond
        exact ⟨_, _, failure, rfl⟩
      have live := Nat.le_of_not_lt beyond
      rw [ite_eq_right beyond]
      by_cases current : limit c len = len
      · obtain ⟨start, pos, h⟩ := delivery id c after cap len bytes damage current
          (current ▸ live) valid
        have first : V2.Log.first after.val len.val cap.val = start.val := by
          unfold V2.Log.first
          omega
        rw [current, ite_eq_right (not_not.mpr rfl), first]
        have empty : start.val = len.val ↔ after.val = len.val := by
          unfold V2.Log.validLimit at valid
          rw [current] at live
          omega
        split at h
        · rename_i good
          have read : V2.Log.read (if damage.isSome then none else some (bytes.map byte))
              start.val len.val = some (((bytes.map byte).take len.val).drop start.val) := by
            rcases good with done | ⟨rfl, fits⟩
            · simp [V2.Log.read, empty.mpr done]
            · exact V2.Log.readable _ (by simpa)
          rw [read]
          exact ⟨_, h, data c start len bytes⟩
        · rename_i bad
          have read : V2.Log.read (if damage.isSome then none else some (bytes.map byte))
              start.val len.val = none := by
            cases damage <;> simp [V2.Log.read, empty] at bad ⊢ <;> simp_all
          rw [read]
          exact ⟨_, h, noData c after⟩
      · cases c with
        | none => exact (current rfl).elim
        | some done =>
          have bad : len.val ≠ done.offset.val := fun h => current (UScalar.eq_of_val_eq h.symm)
          rw [ite_eq_left (show len.val ≠ (limit (some done) len).val from bad)]
          exact ⟨_, mismatch id done after cap len bytes damage live bad, noData (some done) after⟩

def marker : Option log.Marker → Except V2.ErrorCode V2.Log.Completion
  | none | some .Missing => .error .noSuchSession
  | some .Invalid => .error .internal
  | some (.Found c) => .ok (completion c)

def watch (done : follow.Done) : V2.Log.Watch :=
  ⟨match done.changed with | .Ok _ => false | .Err _ => true, done.value.map completion⟩

theorem completionCopies (c : Option Completion) :
    core.option.Option.Insts.CoreCloneClone.clone Completion.Insts.CoreCloneClone c = ok c := by
  cases c <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
    Completion.Insts.CoreCloneClone.clone, exitCopies, lift, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneBool.clone]

def directory (id : String) (m : Option log.Marker) (path : std.path.Path) :=
  m.map fun observed => log.Path.mk id observed path

def registry (id : String) (m : Option log.Marker) (path : std.path.Path)
    (frame : Std.U64) : read.Registry := ⟨⟨directory id m path, ⟨frame⟩⟩⟩

local macro "routeSimp" : tactic => `(tactic|
  simp [follow.Registry.follow, follow.Done.has_changed, follow.Done.borrow, registry, directory,
    logcheck.blocking, core.result.Result.is_err, core.option.Option.is_none, completionCopies,
    follow.Registry.follow.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
    follow.Registry.follow.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultCompletionPairErrorCodeString.call_once,
    follow.Registry.follow.closure_2.Insts.CoreOpsFunctionFnOnceTupleResultProgressPairErrorCodeString.call_once,
    core.option.Option.ok_or_else, core.option.Option.as_deref, core.ops.deref.DerefBoxInst,
    alloc.boxed.Box.deref, std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str, log.completion, log.internal,
    core.result.Result.Insts.CoreOpsTry.branch, core.convert.IntoFrom.into,
    logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_eq, bind_ok,
    watch, marker, V2.Log.select, Except.bind, Except.map, *])

theorem checked (p : FollowParams) (m : Option log.Marker) (live : Option follow.Done)
    (path : std.path.Path) (frame : Std.U64) (fits : p.session.toByteArray.size ≤ Std.U32.max) :
    agrees (follow.Registry.follow (registry p.session m path frame) p live)
      (V2.Log.follow (m.map fun observed => marker (some observed)) (live.map watch)
        (file path) p.after.val
        (p.max_bytes.map UScalar.val) (p.timeout_ms.map UScalar.val)) := by
  have room : p.session.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  have bound : (p.max_bytes.map UScalar.val).getD 65536 = (p.max_bytes.getD 65536#u64).val := by
    cases p.max_bytes <;> rfl
  have timeout : (p.timeout_ms.map UScalar.val).getD 0 = (p.timeout_ms.getD 0#u64).val := by
    cases p.timeout_ms <;> rfl
  have raw (v : Option Std.U64) (defaultVal : Std.U64) :
      core.option.Option.unwrap_or v defaultVal = v.getD defaultVal := by cases v <;> rfl
  simp [V2.Log.follow, V2.tailMaxBytes, bound, timeout, V2.Log.validLimit, follow.Registry.follow,
    maxBytes, lift, raw, core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdU64.le, core.convert.IntoFrom.into,
    logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  by_cases low : 1 ≤ (p.max_bytes.getD 65536#u64).val
  · by_cases high : (p.max_bytes.getD 65536#u64).val ≤ 65536
    · by_cases slow : 300000 < (p.timeout_ms.getD 0#u64).val
      · simp [low, high, slow, Nat.not_le.mpr slow, agrees, error]
      have fast := Nat.le_of_not_lt slow
      have valid : V2.Log.validLimit (p.max_bytes.getD 65536#u64).val := ⟨low, high⟩
      simp [low, high, slow, fast]
      match m with
      | none => routeSimp; exact ⟨_, _, rfl, rfl⟩
      | some m =>
        match live with
        | none =>
          cases m with
          | Missing => routeSimp; exact ⟨_, _, rfl, rfl⟩
          | Invalid => routeSimp; exact ⟨_, _, rfl, rfl⟩
          | Found c => routeSimp; exact result _ (some c) _ _ _ valid
        | some ⟨.Err _, none⟩ => routeSimp; exact ⟨_, _, rfl, rfl⟩
        | some ⟨.Err _, some c⟩ => routeSimp; exact result _ (some c) _ _ _ valid
        | some ⟨.Ok _, c⟩ => routeSimp; exact result _ c _ _ _ valid
    · simp [low, high, agrees, error]
  · simp [low, agrees, error]

namespace Example

theorem unsavedSignal :
    let c : Completion := ⟨.Signal "TERM", 4#u64, false, true⟩
    let p : FollowParams := ⟨"00000000-0000-4000-8000-000000000001", 1#u64, none, some 2#u64⟩
    let f : std.path.Path := .Ok ⟨.Ok 4#u64, [65#u8, 13#u8, 10#u8, 255#u8], none⟩
    let cfg := registry p.session (some .Missing) f 8192#u64
    agrees (follow.Registry.follow cfg p (some ⟨.Err (), some c⟩))
      (.ok ⟨some (.signal "TERM"), [10, 255], 2, 4, false, true⟩) ∧
    agrees (follow.Registry.follow cfg p none) (.error .noSuchSession) := by
  intro c p f cfg
  have fits : p.session.toByteArray.size ≤ Std.U32.max := by rw [U32.max_eq]; decide
  exact ⟨checked p (some .Missing) (some ⟨.Err (), some c⟩) f _ fits,
    checked p (some .Missing) none f _ fits⟩

end Example
end Follow

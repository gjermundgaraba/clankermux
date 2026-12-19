import V2.SnapshotTransfer
import Snapshot
import StreamProof
import SnapshotTransfer.Funs

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer

namespace SnapshotTransferProof

set_option maxHeartbeats 1200000

def octets (xs : List Std.U8) : List UInt8 := xs.map StreamProof.byte

theorem wireBytes (xs : List Std.U8) :
    (octets xs).map UInt8.toBitVec = xs.map (fun x => x.bv) := by
  rw [octets, List.map_map]
  rfl

private theorem pack {n : Nat} (x : BitVec n) (y : BitVec 8) :
    x ++ y = y.setWidth (n + 8) ||| (x.setWidth (n + 8) <<< 8) := by
  rw [BitVec.append_def, BitVec.shiftLeftZeroExtend_eq, BitVec.setWidth'_eq, BitVec.or_comm]

private theorem header {xs : List Std.U8} {n : Nat} (h : n + 10 ≤ xs.length) :
    headerAt (octets xs) n = some ((tagAt xs n).val, (sizeAt xs n).val) := by
  have full : 10 ≤ (xs.drop n).length := by simp; omega
  unfold headerAt octets tagAt sizeAt
  rw [← List.map_drop]
  generalize xs.drop n = rest at *
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at full
  change some ((b.bv ++ a.bv).toNat, (f.bv ++ e.bv ++ d.bv ++ c.bv).toNat) =
    some ((BitVec.fromLEBytes [a.bv,b.bv]).toNat, (BitVec.fromLEBytes [c.bv,d.bv,e.bv,f.bv]).toNat)
  congr 2 <;> apply congrArg BitVec.toNat <;>
    simp only [pack, BitVec.fromLEBytes, List.length_cons, List.length_nil]
  all_goals simp

theorem scan (xs : List Std.U8) (n : Nat) :
    frontier xs .ready n = scanReady (octets xs) n := by
  rw [frontier, scanReady]
  have len : (octets xs).length = xs.length := List.length_map _
  rw [len]
  by_cases h : n + 10 ≤ xs.length
  · simp only [h, ↓reduceIte, header h, recordEnd, rule]
    by_cases full : n + 10 + (sizeAt xs n).val ≤ xs.length
    · by_cases tag : (tagAt xs n).val = 5
      · simp only [tag, ↓reduceIte, full]
      · simp only [tag, ↓reduceIte, full]
        exact scan xs _
    · by_cases tag : (tagAt xs n).val = 5 <;> simp [tag, full]
  · simp [h]
termination_by xs.length - n
decreasing_by omega

theorem ready {b : Slice Std.U8} (room : Room b 10#usize) :
    reads (snapshot.ready_end b) (readyEnd (octets b.val)) := by
  rw [readyEnd, ← scan]
  exact readyFrontier room

private theorem result {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ x, r = ok x ∧ p x := by
  cases r <;> simp_all

private theorem budget : transfer.PULL_BUDGET = ok 65536#usize := by
  unfold transfer.PULL_BUDGET
  obtain ⟨v, op, value⟩ := result
    (Std.Usize.mul_spec (x := 64#usize) (y := 1024#usize) (by scalar_tac))
  rw [op, UScalar.eq_of_val_eq (show v.val = (65536#usize).val by scalar_tac)]

theorem priority (t : transfer.Task) :
    t.priority = ok (t.snapshot.any fun p => Server.historyDue p.live_bytes.val) := by
  cases h : t.snapshot <;>
    simp [transfer.Task.priority, core.option.Option.as_ref, h, core.option.Option.is_some_and,
      transfer.Task.priority.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PendingSnapshotBool.call_once,
      budget, Server.historyDue]

def timestamp (t : transfer.Task) (left : Std.Usize) (now : Nat) :=
  Server.lastOutput t.last_output now (65536 - left.val)

theorem charge (t : transfer.Task) (p : transfer.PendingSnapshot) (left : Std.Usize) (now : Nat)
    (active : t.snapshot = some p) (available : left.val ≤ 65536)
    (space : p.live_bytes.val + (65536 - left.val) ≤ Std.Usize.max) :
    ∃ n : Std.Usize, t.charge left now =
        ok { t with snapshot := some { p with live_bytes := n }, last_output := timestamp t left now } ∧
      n.val = p.live_bytes.val + (65536 - left.val) := by
  obtain ⟨d, hd, vd⟩ := result (Std.Usize.sub_spec (x := 65536#usize) (y := left) (by scalar_tac))
  obtain ⟨n, hn, vn⟩ := result (Std.Usize.add_spec (x := p.live_bytes) (y := d) (by scalar_tac))
  refine ⟨n, ?_, by scalar_tac⟩
  by_cases spent : left.val < 65536 <;>
    simp [transfer.Task.charge, active, budget, hd, hn, timestamp, Server.lastOutput, spent, Nat.sub_eq_zero_iff_le, ← Nat.not_lt]

theorem chargedPriority (t : transfer.Task) (p : transfer.PendingSnapshot)
    (left : Std.Usize) (now : Nat) (active : t.snapshot = some p)
    (allowed : t.priority = ok false) (available : left.val ≤ 65536) :
    ∃ u, t.charge left now = ok u ∧
      u.priority = ok (Server.historyDue (p.live_bytes.val + (65536 - left.val))) ∧
      u.last_output = timestamp t left now := by
  have cap : p.live_bytes.val < 65536 := by
    simpa [priority, active, Server.historyDue] using allowed
  obtain ⟨n, run, val⟩ := charge t p left now active available (by scalar_tac)
  exact ⟨_, run, by simp [priority, val], rfl⟩

theorem inactive (t : transfer.Task) (empty : t.snapshot = none) (left : Std.Usize) (now : Nat) :
    t.send_snapshot_chunk = ok (false, t) ∧ t.charge left now = ok {t with last_output := timestamp t left now} := by
  constructor
  · simp [transfer.Task.send_snapshot_chunk, core.option.Option.as_mut, empty]
    rw [← empty]
  · by_cases spent : left.val < 65536 <;>
      simp [transfer.Task.charge, budget, empty, timestamp, Server.lastOutput, spent,
        Nat.sub_eq_zero_iff_le, ← Nat.not_lt]
    rw [← empty]


private theorem burst (last : Option Nat) (now : Nat) (bytes : Std.U64) (urgent : Bool) :
    transfer.coalesce_until last now bytes urgent = ok
      (last.bind fun t => if 0 < bytes.val ∧ bytes.val < 65536 ∧ ¬urgent ∧ now < t + 1000000 then
          some (t + 1000000) else none) := by
  cases last <;> simp [transfer.coalesce_until, transfer.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, transfer.OUTPUT_COALESCE,
    core.time.Duration.from_millis, std.time.Instant.Insts.CoreOpsArithAddDurationInstant.add, budget,
    lift, core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
    std.time.Instant.Insts.CoreCmpPartialOrdInstant.partial_cmp, transfer.core.bool.Bool.then_some]
  split_ifs <;> simp_all [Nat.compare_eq_lt]

theorem delay (t : transfer.Task) (now : Nat) (stop : Std.U64) (marker : Option Std.U64)
    (s : transfer.Session) (past : t.cursor.offset.val ≤ stop.val) :
    t.delay now stop marker s = ok (Server.burstDeadline t.last_output now t.cursor.offset.val
      stop.val marker.isSome (s.input_offset.map UScalar.val)) := by
  obtain ⟨diff, op, value⟩ := result (Std.U64.sub_spec past)
  cases marker <;> cases h : s.input_offset <;>
    simp [transfer.Task.delay, core.option.Option.is_some, h, op, core.option.Option.is_some_and,
      transfer.Task.delay.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      core.ops.range.Range.contains, core.cmp.impls.PartialOrdU64.le, core.cmp.impls.PartialOrdU64.lt,
      burst, value, Server.burstDeadline]
  split <;> simp_all

abbrev Bytes := alloc.vec.Vec Std.U8

theorem boundary (b : Bytes) (room : Room b.slice 10#usize) :
    ∃ (r : Option Std.Usize) (message : String), r.map UScalar.val = readyEnd (octets b.val) ∧
      Server.boundary (octets b.val) = (match r with
        | some n => .ok n.val
        | none => .error .internal) ∧
      transfer.boundary b = ok (match r with
        | some n => .Ok n
        | none => .Err (.Frame (.Error .Internal message))) := by
  obtain ⟨r, scanned, val⟩ := ready room
  change r.map UScalar.val = readyEnd (octets b.val) at val
  refine ⟨r, "", val, by rw [Server.boundary, ← val]; cases r <;> rfl, ?_⟩
  have same : alloc.vec.Vec.deref b = b.slice := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref]
    rfl
  cases r <;> simp [transfer.boundary, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
    same, scanned, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    transfer.boundary.closure.Insts.CoreOpsFunctionFnTupleStringEnd.call]

theorem advertise {T : Type} (b : Bytes) (c : transfer.proto.message.StreamCursor) (session : T) :
    ∃ n : Std.U64, transfer.advertise b c session = ok (c, session, some n) ∧
      n.val = (octets b.val).length := by
  refine ⟨UScalar.cast .U64 b.len, by simp [transfer.advertise, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, lift], ?_⟩
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq .U64 b.len System.Platform.numBits_le]
  simp [octets]


abbrev Code := transfer.proto.frame.FrameType

def packet (tag : Code) (ch : Std.U32) (s : Slice Std.U8) : transfer.Frame :=
  (tag, ch, ⟨s⟩)

private theorem encode (tag : Code) (ch : Std.U32) (s : Slice Std.U8) :
    transfer.encode_frame tag ch s = ok (packet tag ch s) := by
  obtain ⟨v, copy, same⟩ := result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intros; rfl))
  rw [transfer.encode_frame, copy, bind_ok, same]; rfl

private theorem send (t : transfer.Task) (tag : Code) (s : Slice Std.U8)
    (space : t.writer.val.length < Std.Usize.max) :
    ∃ w : transfer.Writer, t.send tag s = ok { t with writer := w } ∧
      w.val = t.writer.val ++ [packet tag t.channel s] := by
  obtain ⟨w, push, appended⟩ := result (t.writer.push_spec (packet tag t.channel s) space)
  exact ⟨w, by simp [transfer.Task.send, encode, transfer.Writer.send, push], appended⟩

private theorem pieces (s : Slice Std.U8) (t : transfer.Task)
    (positive : 0 < t.max_frame.val)
    (space : t.writer.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ (w : transfer.Writer) (chunks : List (Slice Std.U8)),
      transfer.Task.begin_loop ⟨s, t.max_frame⟩ t = ok {t with writer := w} ∧
      w.val = t.writer.val ++ chunks.map (packet .Snapshot t.channel) ∧
      w.val.length ≤ t.writer.val.length + s.val.length ∧
      chunks.flatMap Slice.val = s.val ∧
      ∀ c ∈ chunks, 0 < c.val.length ∧ c.val.length ≤ t.max_frame.val := by
  rw [transfer.Task.begin_loop, loop.eq_1]
  by_cases empty : s.val = []
  · exact ⟨t.writer, [], by simp [transfer.Task.begin_loop.body, core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, empty], by simp, by simp, by simp [empty], by simp⟩
  have len : 0 < s.val.length := List.length_pos_iff.mpr empty
  let first := Slice.from (s.val.take t.max_frame.val) (by scalar_tac)
  let tail := Slice.from (s.val.drop t.max_frame.val) (by scalar_tac)
  obtain ⟨w, step, extend⟩ := send t .Snapshot first (by omega)
  obtain ⟨out, cs, back, frames, count, same, bounds⟩ :=
    pieces tail { t with writer := w } positive (by simp [extend, tail]; omega)
  refine ⟨out, first :: cs, ?_, by simp [frames, extend], ?_, ?_, ?_⟩
  · have body : transfer.Task.begin_loop.body ⟨s, t.max_frame⟩ t =
        ok (.cont (⟨tail, t.max_frame⟩, {t with writer := w})) := by
      simp [transfer.Task.begin_loop.body,
        core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, empty, first] at step ⊢
      rw [step, bind_ok]
    simp [body]
    exact back
  · simp [extend, tail] at count; omega
  · simp [same, first, tail]
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · simp [first]; omega
    · exact bounds c h
termination_by s.val.length
decreasing_by simp; omega

def emptyBytes := Array.to_slice (Std.Array.empty Std.U8)

def cut (t : transfer.Task) : V2.Cursor := ⟨t.cursor.offset.val, t.cursor.marker.val⟩

def image (t : transfer.Task) (b : Bytes) (r : Std.Usize) : Image :=
  ⟨cut t, octets b.val, r.val⟩

def startFrames (c : V2.Cursor) (n : Nat) (chunks : List (Slice Std.U8)) :=
  Frame.attached c n :: chunks.map (fun s => Frame.snapshot (octets s.val)) ++ [.ready]

theorem start {T : Type} (t : transfer.Task) (b : Bytes) (session : T) (gap : Option Std.U64)
    (room : Room b.slice 10#usize) (valid : readyEnd (octets b.val) ≠ none)
    (positive : 0 < t.max_frame.val)
    (space : t.writer.val.length + b.val.length < Std.Usize.max) :
    ∃ (r : Std.Usize) (n : Std.U64) (w : transfer.Writer) (chunks : List (Slice Std.U8)),
      transfer.boundary b = ok (.Ok r) ∧
      transfer.advertise b t.cursor session = ok (t.cursor, session, some n) ∧
      t.begin b r gap = ok { t with writer := w, snapshot := some ⟨b, r, 0#usize, gap.isSome⟩ } ∧
      w.val = t.writer.val ++ chunks.map (packet .Snapshot t.channel) ++
        [packet .SnapshotReady t.channel emptyBytes] ∧
      w.val.length ≤ t.writer.val.length + r.val + 1 ∧
      Started (image t b r) t.max_frame.val (startFrames (cut t) n.val chunks) := by
  obtain ⟨r, _, scanned, _, scanOk⟩ := boundary b room
  cases r with
  | none => exact (valid scanned.symm).elim
  | some r =>
    have good : readyEnd (octets b.val) = some r.val := scanned.symm
    have le : r.val ≤ b.val.length := by simpa [octets] using (scanBounds good).2
    let s := Slice.from (b.val.slice 0 r.val) (by scalar_tac)
    have val : s.val = b.val.take r.val := by simp [s, List.slice]
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        b { «end» := r } = ok s := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [ite_eq_left (show r.val ≤ b.slice.length from le)]; rfl
    obtain ⟨n, declared, len⟩ := advertise b t.cursor session
    obtain ⟨before, chunks, run, trace, count, payload, bounds⟩ :=
      pieces s t positive (by simp [val]; omega)
    obtain ⟨w, signal, appended⟩ :=
      send {t with writer := before} .SnapshotReady emptyBytes (by simp [val] at count; simp; omega)
    refine ⟨r, n, w, chunks, scanOk, declared, ?_, by simp [appended, trace], ?_, good,
      chunks.map (fun c => octets c.val), ?_, ?_, ?_⟩
    · simp only [transfer.Task.begin, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_ok, index,
        core.slice.Slice.chunks, Nat.ne_of_gt positive, ↓reduceIte, run, lift]
      unfold emptyBytes at signal
      rw [signal, bind_ok]
      simp [core.option.Option.is_some]
    · simp [val] at count
      simp [appended]; omega
    · simp [image, octets, ← List.map_take, ← val, ← payload, List.map_flatMap]; rfl
    · intro c hc
      obtain ⟨s, mem, rfl⟩ := List.mem_map.mp hc
      simpa [octets] using bounds s mem
    · simp [startFrames, image, len, Function.comp_def]

def sent (p : transfer.PendingSnapshot) (n : Std.Usize) : Option transfer.PendingSnapshot :=
  if n.val = p.bytes.val.length then none else some {p with sent := n, live_bytes := 0#usize}

def emitted (ch : Std.U32) (s : Slice Std.U8) (last : Bool) :=
  packet .Snapshot ch s :: if last then [packet .SnapshotEnd ch emptyBytes] else []

theorem chunk (t : transfer.Task) (p : transfer.PendingSnapshot)
    (active : t.snapshot = some p) (valid : p.sent.val ≤ p.bytes.val.length)
    (fits : p.sent.val + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (space : t.writer.val.length + 2 ≤ Std.Usize.max) :
    ∃ (n : Std.Usize) (payload : Slice Std.U8) (w : transfer.Writer),
      t.send_snapshot_chunk = ok (true, {t with writer := w, snapshot := sent p n}) ∧
      n.val = min p.bytes.val.length (p.sent.val + min t.max_frame.val 65536) ∧
      payload.val = (p.bytes.val.drop p.sent.val).take (n.val - p.sent.val) ∧
      w.val = t.writer.val ++ emitted t.channel payload (n.val = p.bytes.val.length) := by
  let d := core.cmp.impls.OrdUsize.min t.max_frame 65536#usize
  have dv : d.val = min t.max_frame.val 65536 := by simp [d, core.cmp.impls.OrdUsize.min_val]
  obtain ⟨endPos, add, value⟩ := result (Std.Usize.add_spec (x := p.sent) (y := d) (by omega))
  let n := core.cmp.impls.OrdUsize.min p.bytes.len endPos
  have nv : n.val = min p.bytes.val.length (p.sent.val + min t.max_frame.val 65536) := by
    simp [n, core.cmp.impls.OrdUsize.min_val, value, dv]
  let data := Slice.from (p.bytes.val.slice p.sent.val n.val) (by scalar_tac)
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      p.bytes { start := p.sent, «end» := n } = ok data := by
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    have okBounds : p.sent ≤ n ∧ n.val ≤ p.bytes.val.length := by simp; omega
    rw [ite_eq_left (show p.sent ≤ n ∧ n.val ≤ p.bytes.slice.length from okBounds)]; rfl
  obtain ⟨w, push, appended⟩ :=
    result (t.writer.push_spec (packet .Snapshot t.channel data) (by omega))
  unfold d at add
  unfold n at index
  have l : p.bytes.len.val = p.bytes.val.length := by simp
  by_cases last : n.val = p.bytes.val.length
  · obtain ⟨out, signal, done⟩ :=
      send {t with snapshot := none, writer := w} .SnapshotEnd emptyBytes
        (by simp [appended]; omega)
    refine ⟨n, data, out, ?_, nv, by simp [data, List.slice], by simp [emitted, last, done, appended]⟩
    have eq := UScalar.eq_of_val_eq (last.trans l.symm)
    unfold emptyBytes at signal
    unfold n at eq
    simp [transfer.Task.send_snapshot_chunk, core.option.Option.as_mut, active,
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, budget, lift, add, index, encode, transfer.Writer.send,
      push, transfer.Task.note_finished, sent, last]
    simp [eq, signal]
  · refine ⟨n, data, w, ?_, nv, by simp [data, List.slice], by simp [emitted, last, appended]⟩
    have ne : n ≠ p.bytes.len := fun eq => last (eq ▸ l)
    unfold n at ne
    simp [transfer.Task.send_snapshot_chunk, core.option.Option.as_mut, active,
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, budget, lift, add, index, encode, transfer.Writer.send,
      push, sent, last, ne]
    rfl

abbrev Observation := Sum transfer.Frame V2.StreamEvent

def project (ch : Std.U32) : Observation → Option Frame
  | .inr ev => some (.stream ev)
  | .inl (tag, actual, data) =>
    if ch ≠ actual then none else
      match tag with
      | .Snapshot => some (.snapshot (octets data.val))
      | .SnapshotReady => if data.val = [] then some .ready else none
      | .SnapshotEnd => if data.val = [] then some .done else none
      | _ => none

private theorem snapshotPacket (ch : Std.U32) (s : Slice Std.U8) :
    project ch (.inl (packet .Snapshot ch s)) = some (.snapshot (octets s.val)) := by
  simp [project, packet]
  rfl

private theorem endPacket (ch : Std.U32) :
    project ch (.inl (packet .SnapshotEnd ch emptyBytes)) = some .done := by
  simp [project, packet, emptyBytes]
  rfl

private theorem readyPacket (ch : Std.U32) :
    project ch (.inl (packet .SnapshotReady ch emptyBytes)) = some .ready := by
  simp [project, packet, emptyBytes]
  rfl

inductive Served : transfer.Task → List Observation → Prop where
  | stop {t} (done : t.snapshot = none) : Served t []
  | history {t u p fs}
      (active : t.snapshot = some p)
      (fits : p.sent.val + min t.max_frame.val 65536 ≤ Std.Usize.max)
      (space : t.writer.val.length + 2 ≤ Std.Usize.max)
      (step : t.send_snapshot_chunk = ok (true, u)) (later : Served u fs) :
      Served t (((u.writer.val.drop t.writer.val.length).map Sum.inl) ++ fs)
  | live {t u p fs} (events : List V2.StreamEvent) (cursor : transfer.proto.message.StreamCursor)
      (left : Std.Usize) (now : Nat) (active : t.snapshot = some p)
      (allowed : t.priority = ok false)
      (credit : left.val + (events.flatMap V2.StreamEvent.payload).length = 65536)
      (step : t.charge left now = ok u) (later : Served {u with cursor} fs) :
      Served t (events.map Sum.inr ++ fs)

open StreamProof in
theorem liveBatch {s c l xs ms split x y n} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (bounds : Finality.Bounds c l xs ms x)
    (start : (history xs ms).Genuine (cursor x.task.cursor))
    (input : frameInput (withSplit s split) x.task.cursor.marker = ok x.pending)
    (run : BatchRun (withSplit s split) x y n) (full : x.budget.val = 65536)
    (t : transfer.Task) (p : transfer.PendingSnapshot) (now : Nat)
    (active : t.snapshot = some p) (allowed : t.priority = ok false)
    (channel : t.channel = x.task.channel) (width : t.max_frame = x.task.max_frame)
    (cutAt : cut t = cursor x.task.cursor) :
    let next : transfer.proto.message.StreamCursor := ⟨y.task.cursor.offset, y.task.cursor.marker⟩
    ∃ events u,
      (y.frames.val.drop x.frames.val.length).map (event t.channel) = events.map some ∧
      (history xs ms).Serves t.max_frame.val 65536 (cut t) events (cursor y.task.cursor) ∧
      y.budget.val + (events.flatMap V2.StreamEvent.payload).length = 65536 ∧
      t.charge y.budget now = ok u ∧
      u.priority = ok (Server.historyDue (p.live_bytes.val +
        (events.flatMap V2.StreamEvent.payload).length)) ∧
      ∀ raw, Served {u with cursor := next} raw → Served t (events.map Sum.inr ++ raw) := by
  intro next
  obtain ⟨events, observed, exactBatch, _, _⟩ := batch r fits bounds start input run
  have ready : Ready c l xs ms x.task.cursor.offset.val x.task.cursor.marker.val :=
    ⟨genuine.mp start, bounds.retained.lo, bounds.retained.kept⟩
  obtain ⟨pending, _, _, _, init, _, chain, _, _, _, spent, _⟩ :=
    replayBatch r fits split x.task x.budget x.frames ready bounds.frame bounds.room bounds.space
  obtain rfl := ok_injective (init.symm.trans input)
  obtain ⟨rfl, _⟩ := batchUnique run chain
  have credit : y.budget.val + (events.flatMap V2.StreamEvent.payload).length = 65536 := by
    have len := congrArg List.length exactBatch.bytes
    have stop := exactBatch.aligned.1
    have step := exactBatch.progress
    simp only [history, cursor, List.length_drop, List.length_append, List.length_map] at len stop step
    omega
  obtain ⟨u, call, forced, _⟩ := chargedPriority t p y.budget now active allowed (by omega)
  rw [show 65536 - y.budget.val = (events.flatMap V2.StreamEvent.payload).length by omega] at forced
  exact ⟨events, u, channel.symm ▸ observed, by rw [width, cutAt, ← full]; exact exactBatch,
    credit, call, forced, fun _ => Served.live events next _ _ active allowed credit call⟩

private theorem stopped {t fs} (h : Served t fs) (empty : t.snapshot = none) : fs = [] := by
  cases h <;> simp_all

private theorem interleave {i limit start frames stop} (events : List V2.StreamEvent)
    (h : During i limit start frames stop) :
    During i limit start (events.map Frame.stream ++ frames) stop := by
  induction events with
  | nil => exact h
  | cons x _ ih => exact .live x ih

theorem Served.follows {t raw} (h : Served t raw) (i : Image)
    (positive : 0 < t.max_frame.val) {p : transfer.PendingSnapshot}
    (active : t.snapshot = some p) (valid : p.sent.val ≤ i.bytes.length)
    (same : octets p.bytes.val = i.bytes) :
    ∃ rest : List Frame, During i t.max_frame.val p.sent.val rest i.bytes.length ∧
      raw.map (project t.channel) = (rest ++ [Frame.done]).map some := by
  induction h generalizing p with
  | stop done => simp [active] at done
  | @live t u p' fs events cursor left now current allowed credit step later ih =>
    have eq := Option.some.inj (current.symm.trans active)
    subst p'
    have cap : p.live_bytes.val < 65536 := by
      simpa [priority, active, Server.historyDue] using allowed
    obtain ⟨n, result, _⟩ := charge t p left now active (by omega) (by scalar_tac)
    have eq := ok_injective (step.symm.trans result)
    subst u
    obtain ⟨rest, legal, trace⟩ := ih positive rfl valid same
    refine ⟨_, interleave events legal, ?_⟩
    simp [List.map_map, Function.comp_def, project] at trace ⊢
    exact trace
  | @history t u p' fs current fits space step later ih =>
    have eq := Option.some.inj (current.symm.trans active)
    subst p'
    have len : i.bytes.length = p.bytes.val.length := by rw [← same]; simp [octets]
    obtain ⟨n, payload, w, call, count, bytes, frames⟩ :=
      chunk t p active (by omega) fits space
    have eq := (Prod.mk.inj (ok_injective (step.symm.trans call))).2
    subst u
    let data := octets payload.val
    have span : n.val = p.sent.val + data.length := by
      simp [data, octets, bytes]; omega
    have split : i.bytes.drop p.sent.val = data ++ i.bytes.drop n.val := by
      have take : data = (i.bytes.drop p.sent.val).take (n.val - p.sent.val) := by
        simp [data, bytes, ← same, octets]
      have drop : (i.bytes.drop p.sent.val).drop (n.val - p.sent.val) = i.bytes.drop n.val := by
        rw [List.drop_drop, Nat.add_sub_of_le (show p.sent.val ≤ n.val by omega)]
      rw [take, ← drop]
      rw [List.take_append_drop]
    have finish : p.sent.val < n.val ∨ n.val = i.bytes.length := by omega
    have le : n.val ≤ i.bytes.length := by omega
    have size : data.length ≤ t.max_frame.val := by omega
    by_cases last : n.val = p.bytes.val.length
    · have nil := stopped later (by simp [sent, last])
      have terminal : During i t.max_frame.val n.val [] i.bytes.length := by
        rw [show n.val = i.bytes.length by omega]; exact .pause
      refine ⟨_, .chunk data split span le size finish terminal, ?_⟩
      simp [frames, nil, emitted, last, snapshotPacket, endPacket, data]
    · obtain ⟨rest, legal, trace⟩ := ih positive (p := {p with sent := n, live_bytes := 0#usize})
        (by simp [sent, last]) le same
      refine ⟨_, .chunk data split span le size finish legal, ?_⟩
      simp [frames, emitted, last, snapshotPacket, data] at trace ⊢
      exact trace

theorem progress (t : transfer.Task) (p : transfer.PendingSnapshot)
    (active : t.snapshot = some p) (positive : 0 < t.max_frame.val)
    (valid : p.sent.val ≤ p.bytes.val.length)
    (fits : p.bytes.val.length + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (space : t.writer.val.length + (p.bytes.val.length - p.sent.val) + 2 ≤ Std.Usize.max) :
    ∃ raw, Served t raw := by
  obtain ⟨n, payload, w, call, count, _, frames⟩ := chunk t p active valid (by omega) (by omega)
  by_cases last : n.val = p.bytes.val.length
  · exact ⟨_, .history active (by omega) (by omega) call (.stop (by simp [sent, last]))⟩
  · obtain ⟨raw, next⟩ := progress {t with writer := w, snapshot := sent p n}
      {p with sent := n, live_bytes := 0#usize} (by simp [sent, last]) positive
      (by simp; omega) fits (by simp [frames, emitted, last]; omega)
    exact ⟨_, .history active (by omega) (by omega) call next⟩
termination_by p.bytes.val.length - p.sent.val
decreasing_by omega

theorem complete {T : Type} (t : transfer.Task) (b : Bytes) (session : T) (gap : Option Std.U64)
    (room : Room b.slice 10#usize) (valid : readyEnd (octets b.val) ≠ none)
    (positive : 0 < t.max_frame.val)
    (fits : b.val.length + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (space : t.writer.val.length + b.val.length + 3 ≤ Std.Usize.max) :
    ∃ (r : Std.Usize) (n : Std.U64) (u : transfer.Task),
      transfer.boundary b = ok (.Ok r) ∧
      transfer.advertise b t.cursor session = ok (t.cursor, session, some n) ∧
      t.begin b r gap = ok u ∧ (∃ raw, Served u raw) ∧
      ∀ raw, Served u raw →
        ∃ frames, Complete (image t b r) t.max_frame.val frames ∧
          some (Frame.attached (cut t) n.val) ::
            (((u.writer.val.drop t.writer.val.length).map Sum.inl ++ raw).map
              (project t.channel)) = frames.map some := by
  obtain ⟨r, n, w, chunks, scanned, declared, boot, trace, count, legal⟩ :=
    start t b session gap room valid positive (by omega)
  have le : r.val ≤ b.val.length := by
    simpa [image, octets] using (scanBounds legal.1).2
  refine ⟨r, n, _, scanned, declared, boot, ?_, ?_⟩
  · refine progress _ ⟨b, r, 0#usize, gap.isSome⟩ rfl positive le fits ?_
    simp; omega
  · intro raw served
    obtain ⟨rest, tail, wire⟩ := served.follows (image t b r) positive rfl
      (by simpa [image, octets] using le) rfl
    refine ⟨_, ⟨_, _, legal, tail, rfl⟩, ?_⟩
    simp [trace, startFrames, Function.comp_def, snapshotPacket, readyPacket] at wire ⊢
    exact wire

namespace Example

private def header (tag : Std.U8) := tag :: List.replicate 9 0#u8

private def data : Bytes := alloc.vec.Vec.from
  (header 0#u8 ++ header 5#u8 ++ header 6#u8) (by simp [header]; scalar_tac)

private def task : transfer.Task :=
  ⟨2#u32, ⟨5#u64, 1#u64⟩, 9#usize, none, alloc.vec.Vec.from [] (by simp),
   false, false, some 0⟩

private def short : Bytes := alloc.vec.Vec.from
  (header 0#u8 ++ [5#u8]) (by simp [header]; scalar_tac)

theorem truncated :
    Server.boundary (octets short.val) = .error .internal ∧
    ∃ message, transfer.boundary short = ok (.Err (.Frame (.Error .Internal message))) := by
  have room : Room short.slice 10#usize :=
    ⟨by change max (max short.val.length _) _ + _ ≤ _; simp [short, header]; scalar_tac,
     fun i h => le_trans (show recordEnd short.val i ≤ 4294967295 from
       (show ∀ n : Fin 2, recordEnd short.val n.val ≤ 4294967295 by decide +kernel)
         ⟨i, by change i + 10 ≤ 11 at h; omega⟩) (by scalar_tac)⟩
  obtain ⟨r, message, scan, decision, call⟩ := boundary short room
  rw [show readyEnd (octets short.val) = none by decide +kernel] at scan
  cases r <;> simp at scan
  exact ⟨decision, message, call⟩

private def live : entry.Task := ⟨⟨5#u64, 1#u64⟩, 9#usize, 2#u32⟩

open FrameExample StreamProof in
theorem history :
    ∃ (r : Std.Usize) (u : transfer.Task) (events : List V2.StreamEvent) (raw : List Observation)
        (frames : List Frame) (left : Std.Usize) (after : transfer.Task),
      task.begin data r (some 3#u64) = ok u ∧ r.val = 20 ∧
      (StreamProof.history bytes markers).Serves 9 65536 (cut task) events ⟨13, 4⟩ ∧
      events.flatMap V2.StreamEvent.payload = [102,103,104,105,106,107,108,109] ∧
      u.charge left 1 = ok after ∧ left.val = 65528 ∧ after.priority = ok false ∧
      Served u (events.map Sum.inr ++ raw) ∧
      Complete (image task data r) task.max_frame.val frames ∧
      frames.flatMap Frame.payload = octets data.val ∧
      some (Frame.attached (cut task) 30) ::
        ((u.writer.val.map Sum.inl ++ events.map Sum.inr ++ raw).map (project task.channel)) =
          frames.map some := by
  have size : data.val.length = 30 := by simp [data, header]
  have small : ∀ i : Fin 21, recordEnd data.val i.val ≤ 4294967295 := by decide +kernel
  have room : Room data.slice 10#usize :=
    ⟨by change max (max data.val.length _) _ + _ ≤ _; scalar_tac,
     fun i h => le_trans (small ⟨i, by change i + 10 ≤ data.val.length at h; omega⟩) (by scalar_tac)⟩
  have first : readyEnd (octets data.val) = some 20 := by decide +kernel
  obtain ⟨r, n, w, _, scanned, announce, boot, _, count, legal⟩ :=
    start task data () (some 3#u64) room (by simp [first]) (by simp [task]) (by simp [task, size]; scalar_tac)
  have front : r.val = 20 := Option.some.inj (legal.1.symm.trans first)
  let p : transfer.PendingSnapshot := ⟨data, r, 0#usize, true⟩
  let t := {task with writer := w, snapshot := some p}
  obtain ⟨s, reach⟩ := FrameExample.history
  have fits : UScalar.inBounds .U64 bytes.length := by simp [bytes, UScalar.inBounds]
  obtain ⟨_, yes, _, resume, _, accept, _⟩ := Reconnect.decisions reach fits 3 live (by decide)
  have can : yes = true := accept.mpr (by decide)
  subst yes
  have aligned : (StreamProof.history bytes markers).Genuine (cursor live.cursor) := by
    simp [StreamProof.history, V2.History.Genuine, cursor, live, markers, resizes, third, last, record, marker, bytes]
  obtain ⟨_, y, _, _, bounds, input, run, _⟩ :=
    enabled reach fits 3 live aligned resume (by decide) 65536#usize
      (by simp [live, UScalar.inBounds]) (by simp [live, bytes, markers, resizes]; scalar_tac)
  obtain ⟨events, u, _, delivered, credit, call, due, next⟩ :=
    liveBatch reach fits bounds aligned input run rfl t p 1 rfl (by rw [priority]; rfl) rfl rfl rfl
  obtain ⟨finish, payload, _⟩ := delivered.all
    (by simp [StreamProof.history, markers, resizes, third, last, record, marker, bytes]) (by change 13 - 5 ≤ 65536; decide)
  have atEnd : cursor y.task.cursor = ⟨13, 4⟩ := finish
  have sentBytes : events.flatMap V2.StreamEvent.payload = [102,103,104,105,106,107,108,109] := payload
  rw [sentBytes] at credit due
  rw [atEnd] at delivered
  have left : y.budget.val = 65528 := by simp at credit; omega
  obtain ⟨a, eq, _⟩ := charge t p y.budget 1 rfl (by omega) (by simp [p]; scalar_tac)
  obtain rfl := ok_injective (call.symm.trans eq)
  obtain ⟨raw, suffix⟩ := progress
    (t := {t with
      snapshot := some {p with live_bytes := a}
      last_output := timestamp t y.budget 1
      cursor := ⟨y.task.cursor.offset, y.task.cursor.marker⟩}) {p with live_bytes := a} rfl
    (by simp [t, task]) (by simp [p, size, front]) (by simp [p, t, task, size]; scalar_tac)
    (by simp [task, front] at count; simp [t, p, size, front]; scalar_tac)
  have joined := next raw suffix
  obtain ⟨r', n', u', scanned', announce', boot', _, follows⟩ :=
    complete task data () (some 3#u64) room (by simp [first]) (by simp [task])
      (by simp [task, size]; scalar_tac) (by simp [task, size]; scalar_tac)
  obtain rfl := core.result.Result.Ok.inj (ok_injective (scanned.symm.trans scanned'))
  obtain rfl := ok_injective (boot.symm.trans boot')
  obtain ⟨frames, valid, projection⟩ := follows _ joined
  obtain ⟨_, advertised, len⟩ := advertise data task.cursor ()
  rw [announce'] at advertised
  simp at advertised
  subst_vars
  refine ⟨_, _, _, _, _, _, _, boot, front, delivered, sentBytes, call, left, due, joined,
    valid, valid.conserves.1, ?_⟩
  simpa [task, len, octets, size, List.append_assoc] using projection


theorem urgent :
    task.delay 0 6#u64 none ⟨some 5#u64⟩ = ok none ∧
    task.delay 0 6#u64 none ⟨some 6#u64⟩ = ok (some 1000000) ∧
    task.delay 0 6#u64 (some 6#u64) ⟨none⟩ = ok none := by
  simp only [delay task 0 6#u64 _ _ (by simp [task])]
  exact ⟨rfl, rfl, rfl⟩

end Example
end SnapshotTransferProof

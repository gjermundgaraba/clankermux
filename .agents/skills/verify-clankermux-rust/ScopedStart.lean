import SnapshotStepProof
import ScopedFixture
import SnapshotPackets
import Threshold

open Aeneas Aeneas.Std Result
open OpenProof ScopedEntry ScopedFixture WriterServeProof
open V2.SnapshotTransfer SnapshotTransferProof Beginning

namespace ScopedStart

def finish : List Std.U8 := [6#u8] ++ List.replicate 9 0#u8
def bytes : SnapshotCapture.Bytes :=
  .from (List.replicate 10 0#u8 ++ [5#u8] ++ List.replicate 9 0#u8 ++ finish)
    (by simp [finish]; scalar_tac)

def source (s : entry.pages.Session) : entry.snapshot_capture.Session := ⟨s, 0#u64, ""⟩

def sample (screen : Nat) (shape : V2.Size.Dimensions) (blob : List UInt8) : Prop :=
  screen = 0 ∧ shape = ⟨80,24⟩ ∧ blob = SnapshotCapture.raw bytes

def liveInput : input.Session :=
  ⟨.Live ⟨⟨0#u64⟩, some ⟨⟨fun _ => true, some 1048576⟩⟩⟩, none, none, false⟩

private theorem checked : Room bytes.slice 10#usize ∧ readyEnd (octets bytes.val) = some 20 := by
  refine ⟨⟨?_, ?_⟩, by decide +kernel⟩
  · change 40 ≤ Std.Usize.max; scalar_tac
  · intro i hi
    change i + 10 ≤ 30 at hi
    have small : recordEnd bytes.slice.val i < 2^31 := by
      have here : i ∈ List.range 21 := List.mem_range.mpr (by omega)
      exact (show ∀ j ∈ List.range 21, recordEnd bytes.slice.val j < 2^31 by decide +kernel) i here
    clear * - small; scalar_tac

private theorem idle {limit events stop}
    (served : (StreamProof.history [] []).Serves limit 65536 ⟨0,0⟩ events stop) :
    stop = ⟨0,0⟩ ∧ events = [] := by
  obtain ⟨atEnd, _⟩ := served.all (by simp [StreamProof.history]) (by simp [StreamProof.history])
  have tracked := served.tracked
  rw [atEnd] at tracked
  exact ⟨atEnd, V2.Client.Scoped.unchanged tracked⟩

private theorem unchanged {t u : transfer.Task} {p b} (active : t.snapshot = some p)
    (okCharge : t.charge b 1 = ok u) :
    u.channel = t.channel ∧ u.max_frame = t.max_frame := by
  unfold transfer.Task.charge at okCharge
  obtain ⟨_, _, okCharge⟩ := success.mp okCharge
  split at okCharge <;> simp only [bind_ok, active] at okCharge <;>
    obtain ⟨_, _, okCharge⟩ := success.mp okCharge <;>
    obtain ⟨_, _, okCharge⟩ := success.mp okCharge <;>
    cases ok_injective okCharge <;> exact ⟨rfl,rfl⟩

def readyRead (r : Std.Usize) : snapshot.Source :=
  ⟨.from (bytes.val.take 20) (by simp), r, 0#usize⟩

def readySource (r : Std.Usize) : snapshot.Source := {readyRead r with next_record := r}

def Buffered (ch : Std.U32) (x : SnapshotCapture.Taken) (r : Std.Usize)
    (writer : transfer.Writer) : Prop :=
  ∃ frames, Complete ((SnapshotCapture.observe x).image r.val) 1048576 frames ∧
    some (Frame.attached (SnapshotCapture.observe x).cursor x.1.val.length) ::
      writer.val.map (fun f => SnapshotTransferProof.project ch (.inl f)) = frames.map some ∧
    (∀ seen, List.IsPrefix seen frames → ∀ b, Room b r →
      octets b.val = seen.flatMap Frame.payload →
      reads (snapshot.step_end b r) (if 30 ≤ b.val.length then some 30 else none)) ∧
    (readyRead r).store_ready = ok (readySource r) ∧
    ∀ b : Slice Std.U8, b.val = finish → ∃ t,
      (readySource r).push b = ok t ∧ t.data.slice = b ∧ t.pos.val = 0 ∧
      t.next_record = 0#usize ∧ reads (snapshot.step_end b 0#usize) (some 10)

theorem buffered {t x r} (ready : ReadyPrefix t x r)
    (same : x.1 = bytes) (atReady : r.val = 20)
    (width : t.max_frame = 1048576#usize) (position : cut t = (SnapshotCapture.observe x).cursor)
    {tail : Slice Std.U8} (last : tail.val = finish) {writer : transfer.Writer}
    (offers : writer.val = t.writer.val ++ emitted t.channel tail true) :
    Buffered t.channel x r writer := by
  obtain ⟨pieces, issued, legal⟩ := ready
  let i := (SnapshotCapture.observe x).image r.val
  let front := startFrames (cut t) x.1.val.length pieces
  let frames := front ++ [Frame.snapshot (octets tail.val)] ++ [.done]
  have payload : i.bytes = octets bytes.val := by
    change octets x.1.val = _
    rw [same]
  have full : Complete i 1048576 frames := by
    rw [width] at legal
    refine ⟨front, [.snapshot (octets tail.val)], legal, ?_, rfl⟩
    change During i 1048576 r.val _ _
    rw [atReady]
    refine .chunk _ ?_ ?_ le_rfl ?_ (.inr rfl) .pause
    · rw [payload, last]; rfl
    · rw [payload, last]; rfl
    · rw [last]; decide
  have boundary : V2.Client.SnapshotStep.inspect .native i.bytes .records r.val =
      some ⟨30,30⟩ := by rw [payload, atReady]; decide +kernel
  refine ⟨frames, full, ?_, ?_, SnapshotStepProof.readyStore _, ?_⟩
  · have one (s : Slice Std.U8) :
        SnapshotTransferProof.project t.channel (.inl (packet .Snapshot t.channel s)) =
          some (.snapshot (octets s.val)) := by simp [SnapshotTransferProof.project, packet]; rfl
    have readyPacket : SnapshotTransferProof.project t.channel (.inl (packet .SnapshotReady t.channel emptyBytes)) =
        some .ready := by simp [SnapshotTransferProof.project, packet, emptyBytes]; rfl
    have lastPacket : SnapshotTransferProof.project t.channel (.inl (packet .SnapshotEnd t.channel emptyBytes)) =
        some .done := by simp [SnapshotTransferProof.project, packet, emptyBytes]; rfl
    simp [frames, front, startFrames, offers, issued, emitted, one, readyPacket, lastPacket,
      List.map_map, Function.comp_def, position]
  · intro seen sub b room stored
    have check := SnapshotStepProof.offeredPrefix full sub room stored
    rw [boundary] at check
    by_cases enough : 30 ≤ b.val.length <;> simpa [Option.filter, enough] using check

  · intro b stored
    let prior := (octets bytes.val).take 20
    have arrived : frames.flatMap Frame.payload = prior ++ octets b.val := by
      rw [full.conserves.1, payload, stored]; rfl
    have room : Room b 0#usize := by
      refine ⟨?_, ?_⟩
      · rw [stored]; change 20 ≤ Std.Usize.max; scalar_tac
      · intro j hj
        rw [stored] at hj ⊢
        change j + 10 ≤ 10 at hj
        rw [show j = 0 by omega]; change 10 ≤ Std.Usize.max; scalar_tac
    have priorBytes : octets (readySource r).data.val = prior.drop 0 := by
      simp [readySource, readyRead, prior, octets]
    have consumed : 0 + r.val ≤ prior.length := by rw [atReady]; exact le_rfl
    have fits : (readySource r).data.val.length - r.val + b.val.length ≤ Std.Usize.max := by
      simp [readySource, readyRead, stored, atReady, finish]; scalar_tac
    obtain ⟨t, pushed, data, _, pos, zero, step⟩ := SnapshotStepProof.offeredPush full
      (List.prefix_refl _) b arrived (readySource r) 0 priorBytes le_rfl consumed fits
    have exactBytes : t.data.slice = b := by
      apply Slice.ext
      apply List.map_injective_iff.mpr (show Function.Injective StreamProof.byte from fun _ _ => StreamProof.bytes_preserved)
      rw [show (readySource r).next_record = r from rfl, atReady] at data
      exact data
    refine ⟨t, pushed, exactBytes, Nat.sub_self _ ▸ pos, zero, ?_⟩
    rw [show (readySource r).next_record = r from rfl, Nat.zero_add, exactBytes, zero, boundary] at step
    have check := step room
    rw [stored, atReady] at check
    exact check

structure Transferred (s : entry.stream.Stream) (site : Site) (current : entry.pages.Session)
    (a first : entry.activation.Task) : Prop where
  trace :
    ∃ (x : SnapshotCapture.Taken) (r : Std.Usize) (packet : entry.opening.Task) (t : transfer.Task)
        (y : BatchState) (b : entry.activation.Task) (charged next : transfer.Task),
      let u := ActivationProof.carry charged b
      (task (seed a)).start current none = ok (false, task (seed a)) ∧
      entry.snapshot_capture.take (source current) bytes = ok x ∧ x.1 = bytes ∧
      x.2.2.id = key ∧ (SnapshotCapture.observe x).cursor = ⟨0,0⟩ ∧
      (task (seed a)).send_attached x.2.1 x.2.2 (some 30#u64) = ok packet ∧
      packet = sending (seed a) x.2.1 x.2.2 (some 30#u64) ∧
      transfer.boundary x.1 = ok (.Ok r) ∧ r.val = 20 ∧
      (resumed (seed a) packet).begin x.1 r none = ok t ∧
      t.channel = site.ch ∧ cut t = (SnapshotCapture.observe x).cursor ∧ ReadyPrefix t x r ∧
      openTurn WriterServeProof.Example.writerAt t (.Err .Empty) (withSplit s s.ring.splitAt) 0 liveInput = ok (.Poll, t) ∧
      (pulling t).fresh (withSplit s s.ring.splitAt) = ok ((y.frames, y.budget), y.task) ∧
      (ActivationProof.post (ActivationProof.observe site.id t) y.task).after
        ⟨none, .Live ⟨withSplit s s.ring.splitAt⟩, readers current⟩ y.frames = ok (.Idle, b) ∧
      t.charge y.budget 1 = ok charged ∧ cut u = cut t ∧
      after WriterServeProof.Example.writerAt u .Idle false false = ok (.History, next) ∧ next.snapshot = none ∧
      (∃ tail : Slice Std.U8, tail.val = finish ∧
        next.writer.val = t.writer.val ++ emitted site.ch tail true) ∧
      Buffered site.ch x r next.writer ∧
      (∀ f ∈ next.writer.val, BatchWire.encoded site.ch f) ∧
      (ActivationProof.observe site.id u).commit_chunk bytes.len bytes.len = ok first ∧
      first = ActivationProof.observe site.id next ∧ first.complete = false
  cutAt : OpenProof.cursor first.cursor = ⟨0,0⟩
  viewer : first.id = site.id
  channel : first.channel = site.ch
  limit : first.max_frame = 1048576#usize

theorem transfer {s site} {target : Target} {conn a current clock} (history : Reachable ring slots [] [] s)
    (actual : target.actual = image s none) (endpoint : Endpoint site target 0)
    (installed : Installed site opening target 0
      (V2.Client.Scoped.fresh (input opening) target.view) conn a none current clock 21#u64) :
    ∃ first, Transferred s site current a first := by
  obtain ⟨p, _, _, start, _⟩ := installed.calls
  obtain ⟨_, permit, info⟩ := Admission.opening site.conn site.ch (gated opening) site.scope
  cases ok_injective (permit.symm.trans start.allowed)
  have equal : p.session = key := congrArg gate.proto.message.Open.session info.1
  have id : current.id = p.session := by rw [installed.updated, actual, equal]; rfl
  have live : current.body = .Live (page s) := by rw [installed.updated, actual]; rfl
  have stamp : current.exited_at = none := by rw [installed.updated, actual]; rfl
  have width := OpenProof.Example.negotiated _ endpoint.limits start.frame
  obtain ⟨row, rows, selected, _⟩ := installed.row
  have present : row ∈ current.attached.val := by simp [rows]
  have encodes : sample 0 ⟨(Pages.full current).cols, (Pages.full current).rows⟩
      (SnapshotCapture.raw bytes) := by
    simp only [Pages.full, live]; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨room, ready⟩ := checked
  obtain ⟨_, chosen, _, _, x, r, n, packet, t, take, same, session, _, coherent, scanned, endPos,
    attachedCall, advertised, size, call, channel, frame, _, active, position, readyFrames, _, cont⟩ :=
    captured start.begin target.valid p site.inc (start.key.trans equal.symm) start.offered
      (old := page s) (by rw [actual]; rfl) history (accepted := current) (test := page s) live
      installed.valid (by rw [installed.updated]) .refl (lost := _) rfl (s := source current) (l := page s)
      live installed.valid rfl (row := row) present selected .refl
      encodes room (by simp [ready]) (by rw [width]; decide)
      (by rw [width]; change 30 + 65536 ≤ Std.Usize.max; clear * -; scalar_tac)
  have readyAt : r.val = 20 := by
    rw [same, ready] at endPos
    exact Option.some.inj endPos.symm
  have count : n = 30#u64 := by
    apply UScalar.eq_of_val_eq
    rw [size]
    change (SnapshotCapture.raw x.1).length = _
    rw [same]; rfl
  subst n
  have cutAt : (SnapshotCapture.observe x).cursor = ⟨0,0⟩ := by
    rw [coherent.position]
    change Pages.coords current.body = _
    rw [live, Pages.history history]; rfl
  obtain ⟨y, events, b, charged, k, writer, log, poll, fresh, served, stage, _, pay, offset,
    final, _, step, length, chunk, commit, released⟩ :=
    cont (later := current) (live := page s) live (id.trans session.symm) .refl
      (by simp [UScalar.inBounds]) (by rw [cutAt]; decide)
      (by simp [UScalar.inBounds]) (by simp; clear * -; scalar_tac) 0 1 liveInput WriterServeProof.Example.writerAt
      (frame.trans width).symm (by rw [WriterProof.pause]; rfl) false false
  rw [stamp] at stage final released
  rw [position, cutAt] at served
  obtain ⟨atEnd, empty⟩ := idle served
  subst events
  have lastByte : k = bytes.len := by
    apply UScalar.eq_of_val_eq
    rw [length, waiting, same, frame, width]
    change min 30 (r.val + 65536) = 30
    omega
  subst k
  obtain ⟨tail, payload, attempts⟩ := chunk
  rw [waiting, same, readyAt] at payload
  rw [waiting, same, channel] at attempts
  have last : tail.val = finish := payload
  have frames : writer.val = t.writer.val ++ emitted site.ch tail true := attempts
  simp [AfterPull, sent, waiting, same, alloc.vec.Vec.len] at step commit
  obtain ⟨ch, size⟩ := unchanged active pay
  have atCut := offset.trans atEnd
  have packets := BatchWire.transfer readyFrames (frame.trans width) tail
    (by rw [last]; decide)
  rw [channel] at packets
  have done : (ActivationProof.carry charged b).completed = false := final
  have noStore : log.val = [] := released
  have blank : log = alloc.vec.Vec.new _ := alloc.vec.Vec.ext _ _ noStore
  subst log
  exact ⟨_, ⟨⟨x, r, packet, t, y, b, charged, _, chosen, take, same, session.trans equal, cutAt,
    attachedCall, advertised, scanned, readyAt, call, channel, position, readyFrames,
    poll, fresh, stage, pay, atCut.trans (position.trans cutAt).symm, step, rfl,
    ⟨tail, last, frames⟩, by
      rw [← channel]
      exact buffered readyFrames same readyAt (frame.trans width) position last (by rw [channel]; exact frames),
      by rw [← frames] at packets; exact packets, commit, rfl, done⟩, atCut, rfl, ch.trans channel, size.trans (frame.trans width)⟩⟩

end ScopedStart

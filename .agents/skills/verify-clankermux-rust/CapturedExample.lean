import ChannelInstall
import Captured
import OpeningExample
import Threshold

open Aeneas Aeneas.Std Result

namespace OpenProof.Example

open V2.Opening V2.Channels

structure Installed (e : Epoch) (site : Site) (registered : entry.pages.Session) : Prop where
  initial : gate.registry_ids.initial = ok site.id
  claimed : RegistryIds.After 0 site.id
  ticket : (Slots.pre site false (.Ok decoded)).ticket 0 = some 0
  placed :
    let i : Instance := ⟨e, site.ch.bv, 0⟩
    ∃ attempt first h next,
      Slots.before site (.Ok ()) true first attempt ∧
      (Slots.erase site.conn site.ch).collect = ok first ∧
      RegistryIds.After 1 (site.id.wrapping_add 1#u64) ∧
      gate.opened.create ⟨registered.id⟩ site.id (gated decoded) 29#u64 false false = ok h ∧
      h.close = 29#u64 ∧ h.id = site.id ∧
      gate.opened.finish site.ch (.Ok h) = ok (.Insert site.ch h) ∧
      first.store_handle site.ch (channelHandle h) = ok next ∧
      Slots.view next = finishStep (Slots.view first) site.ch.bv
        (some (i.publicId, admitted.handle)) ∧
      Rendezvous.slot next site.ch = some (i.publicId, admitted.handle) ∧
      next.drop_close site.ch = ok (some site.id)

private theorem First.install {t site registered task} (first : First t site registered task)
    (e : Epoch) : Installed e site registered := by
  have initial : gate.registry_ids.initial = ok site.id := by
    rw [first.viewer]
    exact RegistryIds.initialized
  have claimed := RegistryIds.After.start initial
  have ticket := Attempt.reserved (x := Slots.pre site false (.Ok decoded)) first.passed 0
  obtain ⟨attempt, prior, trace, ready⟩ := Slots.reserved site (.Ok ()) true false (.Ok decoded) claimed
  have commit := ready (fun _ => rfl)
  rw [ticket] at commit
  obtain ⟨collected, _, _, _, advanced⟩ := commit
  obtain ⟨h, made, finish, same, close, observed⟩ := first.handle
  rw [← first.channel] at finish
  rw [← first.viewer] at same made
  obtain ⟨next, _, store, rows, slot, _⟩ := Slots.issued claimed prior e site.ch h same
  rw [observed] at rows slot
  refine ⟨initial, claimed, ticket, _, _, _, _, trace, collected, advanced, made, close, same,
    finish, store, rows, slot, ?_⟩
  obtain ⟨id, call, read⟩ := Rendezvous.close next site.ch
  rw [slot, Instance.publicId, ← RegistryIds.index claimed] at read
  change id.map (·.val) = some site.id.val at read
  cases id with
  | none => contradiction
  | some k => rw [call, UScalar.eq_of_val_eq (i := k) (j := site.id) (Option.some.inj read)]

end OpenProof.Example

open V2.SnapshotTransfer SnapshotTransferProof
open Beginning

namespace WriterServeProof.Example

def bytes : SnapshotCapture.Bytes :=
  .from (List.replicate 10 0#u8 ++ [5#u8] ++ List.replicate 9 0#u8 ++ [42#u8]) (by simp; scalar_tac)

def capturePage (s : entry.stream.Stream) : entry.pages.Session :=
  { Pages.Example.parked "a" with
    body := .Live ⟨none, ⟨80#u16, 24#u16, "", "/"⟩, s⟩
    exited_at := some "end"
    exit := some (.Code 7#i32) }

def source (s : entry.pages.Session) : entry.snapshot_capture.Session := ⟨s, 4#u64, ""⟩

def exitedInput : input.Session := ⟨.Live ⟨⟨0#u64⟩, none⟩, some "end", none, false⟩

def sample (screen : Nat) (shape : V2.Size.Dimensions) (blob : List UInt8) : Prop :=
  screen = 4 ∧ shape = ⟨80, 24⟩ ∧ blob = SnapshotCapture.raw bytes

theorem exitCaptured :
    ∃ (s : entry.stream.Stream) (valid : Pages.Valid (capturePage s)) (site : OpenProof.Site)
        (registered : entry.pages.Session) (a : entry.activation.Task) (x : SnapshotCapture.Taken)
        (r : Std.Usize) (packet : entry.opening.Task) (t : transfer.Task) (y : BatchState)
        (b : entry.activation.Task) (charged next : transfer.Task) (log : alloc.vec.Vec entry.activation.Effect),
      let u := ActivationProof.carry charged b
      Reachable 4194304#usize 1024#usize [] [⟨1, 0, .Exited (.Code 7#i32)⟩] s ∧
      OpenProof.Example.First ⟨capturePage s, valid⟩ site registered a ∧
      (∀ e, OpenProof.Example.Installed e site registered) ∧
      (readers registered).val = [1#u64] ∧
      (task (seed a)).start registered none = ok (false, task (seed a)) ∧
      entry.snapshot_capture.take (source registered) bytes = ok x ∧ x.1 = bytes ∧
      (SnapshotCapture.observe x).cursor = ⟨0,1⟩ ∧
      (task (seed a)).send_attached x.2.1 x.2.2 (some 21#u64) = ok packet ∧
      packet = sending (seed a) x.2.1 x.2.2 (some 21#u64) ∧
      transfer.boundary x.1 = ok (.Ok r) ∧ r.val = 20 ∧
      (resumed (seed a) packet).begin x.1 r none = ok t ∧
      t.channel = 7#u32 ∧ t.completed = false ∧ cut t = ⟨0,1⟩ ∧ ReadyPrefix t x r ∧
      openTurn writerAt t (.Err .Empty) (withSplit s s.ring.splitAt) 0 exitedInput = ok (.Poll, t) ∧
      (pulling t).fresh (withSplit s s.ring.splitAt) = ok ((y.frames, y.budget), y.task) ∧
      (ActivationProof.post (ActivationProof.observe 1#u64 t) y.task).after
        ⟨some "end", .Live ⟨withSplit s s.ring.splitAt⟩, readers registered⟩ y.frames = ok (.Idle, b) ∧
      t.charge y.budget 1 = ok charged ∧
      b.log.val = [] ∧ u.completed = true ∧ after writerAt u .Idle false false = ok (.History, next) ∧
      next.snapshot = none ∧
      (∃ last : Slice Std.U8, last.val = [42#u8] ∧
        next.writer.val = t.writer.val ++ emitted 7#u32 last true) ∧
      (ActivationProof.observe 1#u64 u).commit_chunk bytes.len bytes.len =
        ok {ActivationProof.observe 1#u64 next with log} ∧
      log.val = [.Store true .Release] := by
  obtain ⟨initial, create⟩ := constructSuccess 4194304#usize 1024#usize
  have fits : UScalar.inBounds .U64 ([] : List Std.U8).length := by simp [UScalar.inBounds]
  obtain ⟨s, exited⟩ := markerSuccess (.start create) (.Exited (.Code 7#i32))
    fits (by simp [UScalar.inBounds]) (by simp only [expired, earlier, List.countP_nil, List.length_nil]; scalar_tac)
  have reach := (Reachable.start create).add exited
  simp only [List.nil_append, List.length_nil] at reach
  let l : entry.pages.Live := ⟨none, ⟨80#u16, 24#u16, "", "/"⟩, s⟩
  have pos := Pages.history (l := l) reach
  have valid : Pages.Valid (capturePage s) := by
    constructor
    · change 0 ≤ Std.U32.max; exact Nat.zero_le _
    · change 1 ≤ Std.U32.max; scalar_tac
    · intro live h
      cases entry.pages.Body.Live.inj h
      change s.ring.items.length ≤ _
      simp [(historyBytes reach).2.2]
    · change (Pages.coords (.Live l)).offset ≤ _
      rw [pos]
      exact Nat.zero_le _
  obtain ⟨site, registered, taskAt, opened⟩ :=
    OpenProof.Example.firstOpen ⟨capturePage s, valid⟩ rfl rfl rfl
  obtain ⟨body, stamp, session, validRow⟩ := OpenProof.registered valid opened.registered
  change registered.exited_at = some "end" at stamp
  obtain ⟨row, rows, project⟩ := List.map_eq_singleton_iff.mp opened.attached
  have owner : row.id = 1#u64 :=
    UScalar.eq_of_val_eq (congrArg V2.AttachmentInfo.channel project)
  have active : (readers registered).val = [1#u64] := by
    simp [readers, rows, owner]
  have image : sample 4 ⟨(Pages.full registered).cols, (Pages.full registered).rows⟩
      (SnapshotCapture.raw bytes) := by
    simp only [Pages.full, body]; exact ⟨rfl,rfl,rfl⟩
  have room : Room bytes.slice 10#usize := by
    constructor
    · change 31 ≤ Std.Usize.max; clear * -; scalar_tac
    · intro i hi
      change i + 10 ≤ 21 at hi
      have small : recordEnd bytes.slice.val i < 2^31 := by
        have here : i ∈ List.range 12 := List.mem_range.mpr (by omega)
        exact (show ∀ j ∈ List.range 12, recordEnd bytes.slice.val j < 2^31 by decide) i here
      clear * - small; scalar_tac
  have ready : readyEnd (octets bytes.val) = some 20 := by decide +kernel
  obtain ⟨_, start, _, _, x, r, n, packet, t, take, same, key, _, coherent, scanned, endPos,
    attachedCall, advertised, size, call,
    channel, frame, done, _, cursor, readyFrames, _, cont⟩ :=
    captured opened.begin valid OpenProof.Example.decoded site.inc rfl opened.offer (old := l) rfl reach (accepted := registered)
      (test := l) body validRow session .refl (lost := _) rfl (s := source registered) (l := l)
      body validRow rfl (row := row) (by simp [source, rows]) owner .refl
      image room (by simp [ready]) (by rw [opened.frame]; decide)
      (by rw [opened.frame]; change 21 + 65536 ≤ Std.Usize.max; clear * -; scalar_tac)
  have readyAt : r.val = 20 := by
    rw [same, ready] at endPos
    exact Option.some.inj endPos.symm
  have count : n = 21#u64 := by
    apply UScalar.eq_of_val_eq
    rw [size]
    change (SnapshotCapture.raw x.1).length = _
    rw [same]; rfl
  subst n
  have cutAt : (SnapshotCapture.observe x).cursor = ⟨0, 1⟩ := by
    rw [coherent.position]
    change Pages.coords registered.body = _
    rw [body]; exact pos
  have kept : (SnapshotCapture.observe x).cursor.covers
      ((StreamProof.history [] [⟨1,0,.Exited (.Code 7#i32)⟩]).minimumTail 4194304 1024) := by
    rw [cutAt]
    decide
  obtain ⟨y, events, b, charged, k, writer, log, poll, fresh, served, stage, sends, pay, _, final, _, step, offset, chunk, commit, released⟩ :=
    cont (later := registered) (live := l) body (session.trans key.symm) .refl fits kept
      (by simp [UScalar.inBounds]) (by simp; clear * -; scalar_tac) 0 1 exitedInput writerAt (frame.trans opened.frame).symm
      (by rw [WriterProof.pause]; rfl) false false
  rw [stamp] at stage
  rw [cursor, cutAt] at served
  obtain ⟨atEnd, empty⟩ := atExit served
  subst events
  have lastByte : k = bytes.len := by
    apply UScalar.eq_of_val_eq
    rw [offset, waiting, same, frame, opened.frame]
    change min 21 (r.val + 65536) = 21
    omega
  subst k
  obtain ⟨tail, payload, attempts⟩ := chunk
  rw [waiting, same, readyAt] at payload
  rw [waiting, same, channel] at attempts
  have last : tail.val = [42#u8] := payload
  have frames : writer.val = t.writer.val ++ emitted 7#u32 tail true := attempts
  have terminal : V2.Activation.done (ActivationProof.status (some "end")) 1 (StreamProof.cursor y.task.cursor) := by
    rw [atEnd]; rfl
  simp [AfterPull, sent, waiting, same, stamp, terminal, StreamProof.history, alloc.vec.Vec.len]
    at step final commit released
  exact ⟨s, valid, site, registered, taskAt, x, r, packet, t, y, b, charged, _, log, reach, opened,
    opened.install,
    active, start, take, same, cutAt, attachedCall, advertised, scanned, readyAt, call,
    channel, done, cursor.trans cutAt, readyFrames, poll, fresh, stage, pay, by simpa using sends, final, step,
    rfl, ⟨tail, last, frames⟩, commit, released⟩

end WriterServeProof.Example

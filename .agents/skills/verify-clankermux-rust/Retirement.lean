import V2.CloseSave
import PublicationRetirement
import SaveCaptureProof
import Shutdown
import AttachmentEnd

open Aeneas Aeneas.Std Result V2.Withdrawal
namespace Withdrawal

def applyMark (out : List lifecycle.Removal) (held : Std.U64) (s : lifecycle.Session) : lifecycle.Session :=
  out.foldl (fun prior effect =>
    match effect with
    | .Mark who flag => if who = held then {prior with removed := flag} else prior
    | _ => prior) s

theorem remove (s : lifecycle.State) (old : V2.SaveCut.State)
    (fits : old.key.id.toByteArray.size ≤ Std.U32.max)
    (slot : Life.slot (s.sessions (toStr old.key.id fits)) = old.slot)
    (screen : Std.U64) (identity : screen.val = old.key.handle)
    (current : lifecycle.Session) (keyed : current.id = old.key.id) (same : Life.terminal current = old.terminal)
    (visible : V2.SaveCut.visible old) (sessions : Nat → closing.Session) :
    let key := toStr old.key.id fits
    ∃ next out batches,
      lifecycle.remove_now s old.key.id [] = ok (next, out) ∧
      Life.slot (next.sessions key) = (retired old).slot ∧
      Life.unchanged s next key ∧ Publication.visible (Publication.slots next) old.key.id = false ∧
      (out.map Life.removed).mapM (AttachmentEnd.sendRemoval sessions) = ok batches ∧
      batches.flatten = (V2.AttachmentEnd.targets false (AttachmentEnd.viewers (sessions screen.val))).map
        (AttachmentEnd.attempt .Removed) ∧
      applyMark out screen current = {current with removed := true} ∧
      (applyMark out screen current).id = old.key.id ∧
      Life.terminal (applyMark out screen current) = (retired old).terminal ∧
      (applyMark out screen current).gone = ok true ∧
      ∀ other, other ≠ screen → applyMark out other current = current := by
  intro key
  have present : old.slot.screen = some old.key.handle := visible
  have actual : Publication.terminal (Publication.slots s old.key.id) = some screen := by
    have seen : (Publication.terminal (Publication.slots s old.key.id)).map UScalar.val =
        (Life.slot (s.sessions key)).screen := by
      simp only [Publication.slots, dite_eq_left fits]
      rcases s.sessions key with _ | (_ | _) <;> rfl
    apply Option.map_injective (show Function.Injective (UScalar.val : Std.U64 → Nat) from
      fun _ _ h => UScalar.eq_of_val_eq h)
    rw [seen, slot, present, Option.map_some, identity]
  obtain ⟨next, retire, gone⟩ := Publication.retirement s old.key.id fits
  have bytesFit : old.key.id.utf8ByteSize ≤ Std.U32.max := by simpa using fits
  have result : lifecycle.remove_now s old.key.id [] = ok (next,
      [.Mark screen true, .Close screen .Removed, .Wake screen, .Erase old.key.id,
       .SessionRemoved old.key.id]) := by
    simp [lifecycle.remove_now, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      alloc.string.String.as_str, bytesFit, retire, actual, lifecycle.Trace.emit,
      alloc.string.String.Insts.CoreCloneClone.clone]
  obtain ⟨after, out, batches, call, other, model, closed, attempted, _⟩ :=
    AttachmentEnd.retired s old.key.id fits sessions
  cases ok_injective (call.symm.trans result)
  rw [slot] at model attempted
  have marked : Life.terminal {current with removed := true} = (retired old).terminal := by
    simp [retired, V2.Lifecycle.retire, present, ← same, Life.terminal]
  refine ⟨_, _, _, result, congrArg Prod.fst model, other, gone, closed, ?_, by simp [applyMark],
    by simp [applyMark, keyed], by simpa [applyMark] using marked, ?_, ?_⟩
  · simpa [V2.Lifecycle.removePlan, V2.Lifecycle.retire, present,
      V2.AttachmentEnd.audience, identity] using attempted
  · rw [(Life.classify _).2.1]
    simpa [applyMark] using show (Life.terminal {current with removed := true}).gone from
      marked.symm ▸ (hidden old visible).2.1
  · intro h other
    simp [applyMark, Ne.symm other]

open SaveCapture V2.SaveCut

def erased (encodes : V2.SnapshotCapture.Encodes) (screen : Nat) (x : Locked) (a : Attempt x)
    (h : V2.History) (bytes : SnapshotCapture.Bytes) (old : State) (pgid slave : Std.U64) :=
    let p := packet x a bytes
    p.key = old.key ∧ a.after.terminal.id = old.key.id ∧
    shutdown.worker ⟨a.after.terminal, pgid, slave⟩ = ok .Remove ∧
    Issued encodes screen x a bytes h ∧
    ∃ (file : persist.ParkFile) (generation : Std.U64) (done : parking.Finish SaveTurn.Bytes persist.ParkFile),
      let report := SaveTurn.saved a.sys a.root file generation bytes.slice
      let response : core.result.Result Unit persist.Error :=
        if report.outcome.ok then .Ok () else .Err .Other
      Persist.file file = p.file ∧ file.session.id = old.key.id ∧ generation.val = p.generation ∧
      (do let gone ← a.after.terminal.gone
          parking.captured ⟨a.last⟩ (.Ok (some (bytes.slice, file))) a.millis
            (SaveTurn.translated response) gone) = ok (done, ⟨generation⟩) ∧
      persist.write a.sys a.root file generation bytes.slice = ok (response, {a.sys with world := report.world}) ∧
      SaveTurn.completed done = .remove ∧
      SaveTurn.afterWrite {a.sys with world := report.world} a.root x.state.key x.fits done =
        ok {a.sys with world := report.world.issue (.removeTree (a.root ++ [old.key.id]))}

theorem afterRetirement {encodes : V2.SnapshotCapture.Encodes} {screen : Nat}
    (x : Locked) (a : Attempt x)
    (bytes : SnapshotCapture.Bytes) (h : V2.History) (issued : Issued encodes screen x a bytes h)
    (old : State) (key : old.key = x.state.key) (visible : V2.SaveCut.visible old)
    (atMark : Life.terminal a.after.terminal = (retired old).terminal)
    (pgid slave : Std.U64) :
    erased encodes screen x a h bytes old pgid slave := by
  unfold erased
  intro p
  have again := issued
  obtain ⟨_, _, _, _, _, _, _, _, _, _, file, _, projected, _, _, delivered⟩ := again
  obtain ⟨n, done, generated, measured, _, written, completed, cleanup, _⟩ := delivered
  have gone : (Life.terminal a.after.terminal).gone := by rw [atMark]; exact (hidden old visible).2.1
  have id : a.after.terminal.id = old.key.id := by rw [a.after.id, a.after.same, key]
  have named : file.session.id = old.key.id :=
    (congrArg (fun v => v.session.id) projected).trans (congrArg Key.id key.symm)
  refine ⟨key.symm, id, ?_, issued, file, n, done, projected, named, generated, measured,
    written, ?_, ?_⟩
  · simp [shutdown.worker, shutdown.Session.gone, (Life.classify a.after.terminal).2.1, gone]
  · rw [completed]
    simp [decision, gone]
  · simpa [V2.SaveCut.cleanup, gone, key] using cleanup

theorem removedSave {encodes : V2.SnapshotCapture.Encodes} {screen : Nat}
    (x : Locked) (a : Attempt x)
    (bytes : SnapshotCapture.Bytes) (h : V2.History) (issued : Issued encodes screen x a bytes h)
    (s : lifecycle.State) (old : State)
    (fits : old.key.id.toByteArray.size ≤ Std.U32.max)
    (slot : Life.slot (s.sessions (toStr old.key.id fits)) = old.slot)
    (handle : Std.U64) (identity : handle.val = old.key.handle)
    (current : lifecycle.Session) (keyed : current.id = old.key.id)
    (same : Life.terminal current = old.terminal) (visible : V2.SaveCut.visible old)
    (marked : a.after.terminal = {current with removed := true})
    (recheck : a.after.state = retired old)
    (sessions : Nat → closing.Session) (pgid slave : Std.U64) :
    ∃ next out batches,
      lifecycle.remove_now s old.key.id [] = ok (next, out) ∧
      (out.map Life.removed).mapM (AttachmentEnd.sendRemoval sessions) = ok batches ∧
      batches.flatten = (V2.AttachmentEnd.targets false (AttachmentEnd.viewers (sessions handle.val))).map
        (AttachmentEnd.attempt .Removed) ∧
      a.after.terminal = applyMark out handle current ∧ a.after.terminal.gone = ok true ∧
      Life.slot (next.sessions (toStr old.key.id fits)) = a.after.state.slot ∧
      Pending x.state old a.millis.val (packet x a bytes) ∧
      erased encodes screen x a h bytes old pgid slave := by
  obtain ⟨next, out, batches, call, hidden, _, _, sent, targets, mark, _, applied, gone, _⟩ :=
    remove s old fits slot handle identity current keyed same visible sessions
  have observed := marked.trans mark.symm
  have again := issued
  obtain ⟨_, _, _, _, _, _, _, coherent, _⟩ := again
  have pending := pendingWrite coherent old visible a.after.state recheck a.after.same a.serialized a.rechecked
  refine ⟨next, out, batches, call, sent, targets, observed, by rw [observed, gone], hidden.trans ?_, pending,
    afterRetirement x a bytes h issued old pending.1 visible (by rw [observed, applied]) pgid slave⟩
  rw [recheck]

namespace Example

open SaveCapture.Example

theorem erase (io : os.Sys) (sessions : Nat → closing.Session) :
    ∃ (x : Locked) (a : Attempt x) (current : lifecycle.Session) (s next : lifecycle.State)
      (out : List lifecycle.Removal) (batches : List (List (V2.AttachmentEnd.Route × closing.Ending))),
      let old := {x.state with lastGeneration := 12}
      let p := packet x a bytes
      a.sys = io ∧ a.root = ["sessions"] ∧ p.key = ⟨"s", 88⟩ ∧
      p.generation = 12 ∧ p.file.session.cursor = ⟨13,4⟩ ∧ p.file.session.exit = some (.code 7) ∧
      current.removed = false ∧ lifecycle.remove_now s old.key.id [] = ok (next, out) ∧
      (out.map Life.removed).mapM (AttachmentEnd.sendRemoval sessions) = ok batches ∧
      batches.flatten = (V2.AttachmentEnd.targets false (AttachmentEnd.viewers (sessions 88))).map
        (AttachmentEnd.attempt .Removed) ∧
      x.state.schedule.started = some 10 ∧ a.after.state.lastGeneration = 12 ∧
      a.after.terminal = applyMark out 88#u64 current ∧ a.after.terminal.gone = ok true ∧
      a.after.state = retired old ∧
      x.state.lastGeneration = 11 ∧ a.millis.val = 9 ∧ Pending x.state old a.millis.val p ∧
      erased image 15 x a (StreamProof.history FrameExample.bytes FrameExample.markers) bytes old 0#u64 0#u64 := by
  obtain ⟨x, a, _, _, issued, key, _, _, gen, cursor, exit, _, _, started, counter, sys, root, before, millis, slot,
    current, id, prior, same, marked, after⟩ := SaveCapture.Example.removed io
  let old := {x.state with lastGeneration := 12}
  let s : lifecycle.State := ⟨fun k => if k = toStr old.key.id x.fits then some (.Standalone 88#u64) else none⟩
  have found : Life.slot (s.sessions (toStr old.key.id x.fits)) = old.slot := by
    simp [s, Life.slot, old, slot, V2.Lifecycle.standalone]
  have ident : x.state.key = ⟨"s",88⟩ := key
  have seen : visible old := by simp [visible, old, slot, ident, V2.Lifecycle.standalone]
  have actual : a.after.state = retired old := by
    rw [after]
    simp [retired, old, slot, ident, V2.Lifecycle.retire, V2.Lifecycle.standalone, V2.Lifecycle.vacant]
  obtain ⟨next, out, batches, call, sent, targets, effect, gone, _, pending, cleaned⟩ :=
    removedSave x a bytes _ issued s old x.fits found 88#u64 (by rw [show old.key = _ from ident]; rfl)
      current id same seen marked actual sessions 0#u64 0#u64
  exact ⟨x, a, current, s, next, out, batches, sys, root, key, gen, cursor, exit, prior, call,
    sent, targets, started, counter, effect, gone, actual, before, millis, pending, cleaned⟩

end Example

def viewers (s : shutdown.Session) (rows : alloc.vec.Vec closing.Attachment) : closing.Session :=
  ⟨match s.session.body with | .Live _ => .Live () | .Parked _ => .Parked (),
    s.session.exited_at, s.session.removed, rows⟩

theorem stopping (s : shutdown.Session) (rows : alloc.vec.Vec closing.Attachment) :
    let session := viewers s rows
    let terminal := Life.terminal s.session
    AttachmentEnd.statusOf session = terminal.status ∧
    shutdown.ending s = ok (.Stopping, if terminal.running then some (s.pgid,s.slave,.HUP) else none) ∧
    ∃ out, closing.stop session = ok out ∧
      AttachmentEnd.Sent out (V2.AttachmentEnd.targets false (AttachmentEnd.viewers session)) .Stopping := by
  intro session terminal
  obtain ⟨out, close, sent, _⟩ := AttachmentEnd.stopped session
  refine ⟨?_, ShutdownCheck.notices s, out, close, sent⟩
  cases body : s.session.body <;>
    simp [session, terminal, viewers, Life.terminal, AttachmentEnd.statusOf, V2.Lifecycle.Terminal.status, body]

end Withdrawal

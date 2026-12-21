import Life
import PagesObservation

open Aeneas Aeneas.Std Result lifecycle

namespace ExitSnapshot

def page (snap : Snapshot) (pid : Option Std.U32) (base : entry.pages.Session)
    (term : entry.pages.Screen) : entry.pages.Session :=
  { base with
    id := snap.id
    on_exit := match snap.on_exit with | .Keep => .Keep | .Remove => .Remove
    exited_at := snap.exited_at
    exit := snap.exit.map copied
    body := .Live ⟨pid, term, snap.stream⟩ }

structure Payload (s : Session) (e : proto.message.Exit) (atTime : String)
    (bytes markers : Nat) (t : entry.proto.message.Session) : Prop where
  id : t.id = s.id
  status : t.status = .Exited
  policy : Pages.onExit t.on_exit = (Life.terminal s).onExit
  stamp : t.exited_at = some atTime
  exit : t.exit = some (copied e)
  value : t.exit.map StreamProof.exit = some (Life.exit e)
  offset : t.offset.val = bytes
  marker : t.marker.val = markers

theorem source {s : Session} {v : Live} {e : proto.message.Exit} {stamp : String}
    (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    {snap next after} (call : s.end e stamp = ok (snap, next)) (body : next.body = .Live after) :
    snap = ⟨next.id, next.on_exit, after.stream, some (after.stream, .Exit),
      next.exit, next.exited_at, false⟩ ∧ after.pid = v.pid ∧ next.exit = some e := by
  obtain ⟨i, inc, _⟩ := checkedSum s.revision (1#u64) revision rfl
  rw [Life.endCall s v e stamp live i inc fits] at call
  obtain ⟨_, _, eq⟩ := success.mp call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective eq)
  cases body
  exact ⟨rfl, rfl, rfl⟩

private theorem exactExit : Function.Injective StreamProof.exit := by
  intro a b h
  cases a <;> cases b <;> simp [StreamProof.exit] at h ⊢
  · exact IScalar.eq_of_val_eq h
  · exact h

theorem capture (s : Session) (v : Live) (e : proto.message.Exit) (stamp : String)
    (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    {c l xs ms} (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1))
    {snap next} (call : s.end e stamp = ok (snap, next))
    (base : entry.pages.Session) (term : entry.pages.Screen)
    (titleLen : term.caption.utf8ByteSize ≤ Std.U32.max)
    (pathLen : term.path.utf8ByteSize ≤ Std.U32.max) :
    ∃ t, (page snap v.pid base term).to_proto false = ok t ∧
      Payload s e stamp xs.length (ms.length + 1) t := by
  obtain ⟨_, _, after, entries, run, body, _, _, id, policy, same, time, _, _, _, _, _,
    reached, history, _⟩ := Life.close s v e stamp live fits revision reach total seq room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (call.symm.trans run))
  obtain ⟨fields, _, code⟩ := source live fits revision call body
  let observed := page snap v.pid base term
  let screen : entry.pages.Live := ⟨v.pid, term, snap.stream⟩
  have marked : Reachable c l xs entries snap.stream := by rw [fields]; exact reached
  have count : entries.length = ms.length + 1 := by
    simpa [StreamProof.history, V2.Lifecycle.close, V2.History.mark] using
      congrArg (fun h => h.markers.length) history
  have cursor : Pages.coords observed.body = ⟨xs.length, ms.length + 1⟩ := by
    rw [← count]
    exact Pages.history (l := screen) marked
  have valid : Pages.Valid observed := by
    refine ⟨titleLen, pathLen, ?_, ?_⟩
    · intro a eq
      cases eq
      have ⟨_, _, ring⟩ := historyBytes marked
      change snap.stream.ring.items.length ≤ _
      rw [ring, List.length_drop]
      scalar_tac
    · rw [cursor]
      change xs.length ≤ Std.U64.max
      scalar_tac
  obtain ⟨t, read, view⟩ := Pages.session observed valid false
  have result : t.exit.map StreamProof.exit = some (Life.exit e) := by
    change (Pages.project t).exit = _
    rw [view]
    change ((snap.exit.map copied).map StreamProof.exit) = _
    rw [same, code]
    cases e <;> rfl
  have coords : (Pages.project t).cursor = ⟨xs.length, ms.length + 1⟩ := by
    rw [view]
    exact cursor
  refine ⟨t, read, ?_, ?_, ?_, ?_, ?_, result, congrArg V2.Cursor.offset coords,
    congrArg V2.Cursor.marker coords⟩
  · exact (congrArg V2.Session.id view).trans id
  · have status : Pages.status t.status = .exited := by
      change (Pages.project t).status = _
      rw [view]
      simp [V2.Session.view, Pages.full, observed, page, time, V2.Status.ofObservation]
    cases h : t.status <;> simp [h, Pages.status] at status ⊢
  · change (Pages.project t).onExit = _
    rw [view]
    cases h : s.on_exit <;>
      simp [V2.Session.view, Pages.full, observed, page, policy, h, Pages.onExit, Life.terminal]
  · exact (congrArg V2.Session.exitedAt view).trans time
  · apply Option.map_injective exactExit
    rw [result]
    cases e <;> rfl

theorem witness (base : entry.pages.Session) :
    let bytes := Slice.from [65#u8, 66#u8] (by scalar_tac)
    let screen : entry.pages.Screen := ⟨81#u16, 24#u16, "t", "/"⟩
    let start := fun y => { Life.session y none with id := base.id }
    ∃ x y snap next t,
      entry.stream.Stream.new (1#usize) (1#usize) = ok x ∧ x.append bytes = ok y ∧
      y.latest_seq.val = 0 ∧ (start y).end (.Code (7#i32)) "stamp" = ok (snap, next) ∧
      (page snap none base screen).to_proto false = ok t ∧
      t.id = base.id ∧ t.status = .Exited ∧ t.exit = some (.Code (7#i32)) ∧
      t.offset.val = 2 ∧ t.marker.val = 1 := by
  intro bytes screen start
  obtain ⟨x, new⟩ := constructSuccess (1#usize) (1#usize)
  obtain ⟨y, write⟩ := appendSuccess (.start new) bytes
    (by change UScalar.inBounds .U64 2; scalar_tac) (by change UScalar.inBounds .Usize 2; scalar_tac)
  let v : Live := ⟨none, none, y, ⟨⟨Life.empty, Life.empty⟩⟩⟩
  have reach := Reachable.append (.start new) write
  have fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max :=
    by simp [v, Life.empty, alloc.vec.Vec.val]
  have revision : UScalar.inBounds .U64 ((start y).revision.val + 1) :=
    by simp [start, Life.session, UScalar.inBounds]
  have total : UScalar.inBounds .U64 ([65#u8, 66#u8].length) := by scalar_tac
  have seq : UScalar.inBounds .U64 1 := by scalar_tac
  have room : UScalar.inBounds .Usize 1 := by scalar_tac
  obtain ⟨snap, next, _, call, _⟩ := Life.dispatch (start y) (19#u64) (.Code (7#i32))
    "stamp" (3#u64) false (v := v) rfl fits revision reach total seq room
  obtain ⟨t, read, result⟩ := capture _ v _ _ rfl fits revision reach total seq room call
    base screen (by change 1 ≤ Std.U32.max; scalar_tac) (by change 1 ≤ Std.U32.max; scalar_tac)
  exact ⟨x, y, snap, next, t, new, write, (historyMarkers reach).2.1,
    call, read, result.id, result.status, result.exit, result.offset, result.marker⟩

end ExitSnapshot

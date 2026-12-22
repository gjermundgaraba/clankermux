import NativeBatch
import Echo

open Aeneas Aeneas.Std Result client_step
open Handshake StreamProof

namespace NativeReconnect

variable {H : Type} (h : Handler H) (d : core.default.Default H)

structure SessionDecode (read : entry.proto.message.Session → client.proto.message.Session) : Prop where
  id : ∀ info, (read info).id = info.id
  exited : ∀ info, (Pages.project info).status = .exited → (read info).status = .Exited
  exit : ∀ info, (read info).exit = info.exit

def offered (s : Attachment H) : entry.proto.message.StreamCursor :=
  ⟨s.cursor.offset, s.cursor.marker⟩

structure Attached (x : Login) (s : Attachment H) (conn : Connection) (factory : Factory H)
    (before after : entry.pages.Session) (read : entry.proto.message.Session → client.proto.message.Session)
    (seed : entry.proto.message.StreamCursor) (next : Attachment H) : Prop where
  calls : ∃ n info,
    let pos := offered s
    let task := entry.opening.Task.mk 1#u32 seed none
    login h d true x s conn = ok ((1#u32, cli true conn.welcome x s), put s conn.welcome n) ∧
    (cli true conn.welcome x s).resume = some s.cursor ∧
    entry.opening.offer ⟨conn.welcome.incarnation⟩ (input true conn.welcome x s) before = ok (.Ok (some pos)) ∧
    task.start after (some pos) = ok (true, ⟨1#u32, pos,
      some (.Attached, 1#u32, ⟨pos.offset, pos.marker, info.cols, info.rows, info, none⟩)⟩) ∧
    Pages.project info = (Pages.full after).view false ∧
    (put s conn.welcome n).attached h d
      ⟨pos.offset, pos.marker, info.cols, info.rows, read info, none⟩ factory = ok (.Ok (), next, factory) ∧
    next.session = some (read info) ∧ (read info).exit = info.exit
  description : (Pages.full after).status = .exited → NativeReceive.exited next
  unchanged : next.state = s.state ∧ next.cursor = s.cursor

theorem retained (x : Login) (s : Attachment H) (conn : Connection) (factory : Factory H)
    {terminal} (active : s.state = .Streaming terminal)
    (current : conn.welcome.incarnation = s.cursor.incarnation)
    (target : s.session.map (·.id) = some x.opts.session)
    {before after : entry.pages.Session} (valid : Pages.Valid before) (later : Pages.Valid after)
    (lookup : before.id = x.opts.session) (same : after.id = before.id)
    {old new c k xs ms ys ns} (first : before.body = .Live old) (last : after.body = .Live new)
    (source : Reachable c k xs ms old.stream)
    (ready : Ready c k xs ms s.cursor.offset.val s.cursor.marker.val)
    (growth : Reconnect.Grows old.stream xs ms new.stream ys ns)
    (kept : (cursor (offered s)).covers ((history ys ns).minimumTail c.val k.val))
    (legal : Finality.Legal ys ns) (fits : UScalar.inBounds .U64 ys.length)
    (markers : ns.length < Std.U64.max)
    {read} (json : SessionDecode read) (seed : entry.proto.message.StreamCursor)
    (width : Std.Usize) (welcome : width.val = V2.cap conn.welcome.limits.max_frame.val Std.Usize.max)
    (frame : 8 < width.val) (cap : width.val ≤ 1048576)
    (room : UScalar.inBounds .U64 (s.cursor.offset.val + 65536))
    (space : ns.length - s.cursor.marker.val +
      min (ys.length - s.cursor.offset.val) 65536 < Std.Usize.max) :
    let task : entry.Task := ⟨offered s, width, 1#u32⟩
    let stream := withSplit new.stream new.stream.ring.splitAt
    let full := history ys ns
    ∃ next z traces events,
      Attached h d x s conn factory before after read seed next ∧
      next.state = .Streaming terminal ∧
      task.max_frame.val = V2.cap conn.welcome.limits.max_frame.val Std.Usize.max ∧
      ResumedBatch.Sent stream task z full traces events ∧
      (cursor task.cursor ≠ full.cursor → events ≠ [] ∧ traces.val ≠ []) ∧
      ∀ p base frames, List.Forall₂ (NativeBatch.Received task.channel task.max_frame.val p) traces.val frames →
        NativeBatch.Resizes h d p next base frames →
        ∃ final calls, NativeBatch.Applied h d p next base frames events (cursor z.cursor) final calls := by
  intro task stream full
  obtain ⟨now, aligned⟩ := Reconnect.growth source ready growth
  have genuine : full.Genuine (cursor task.cursor) := StreamProof.genuine.mpr aligned
  have resumed : full.bootstrap (full.minimumTail c.val k.val) (some (saved s.cursor).cursor) =
      .resume (cursor task.cursor) := by
    change full.bootstrap _ (some (cursor task.cursor)) = _
    have covered : (cursor task.cursor).covers (full.minimumTail c.val k.val) := kept
    simp only [V2.History.bootstrap, covered, genuine.1, genuine.2.1, decide_true, Bool.and_self, ↓reduceIte]
  obtain ⟨n, login, offer, proposed, step⟩ :=
    echo h d x s conn factory active current target valid later lookup same first last source ready.valid
      growth read json.id seed
  dsimp only [full] at resumed
  rw [resumed] at step
  obtain ⟨info, _, view, start, _, attached⟩ := step
  let next := {put s conn.welcome n with session := some (read info)}
  have fresh : next.state = .Streaming terminal := active
  obtain ⟨z, traces, events, sent⟩ := ResumedBatch.send now legal fits new.stream.ring.splitAt task
    genuine kept frame cap room space
  refine ⟨next, z, traces, events, ⟨⟨n, info, login, offer, proposed, start, view, attached, rfl, json.exit info⟩,
    ?_, rfl, rfl⟩, fresh, welcome, sent, ResumedBatch.pending now sent, ?_⟩
  · intro ended
    have status := json.exited info (by rw [view]; exact ended)
    simp [NativeReceive.exited, next, status]
  · intro p base frames received resize
    exact NativeBatch.receive h d p sent (by simp [history]; scalar_tac)
      (by simpa [history] using markers) next base fresh rfl frames received resize

end NativeReconnect

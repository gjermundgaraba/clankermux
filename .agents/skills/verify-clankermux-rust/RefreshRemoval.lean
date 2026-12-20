import PublicationRemoval
import Refresh

open Aeneas Aeneas.Std Result entry entry.journal
open V2.Refresh

namespace Refresh

def ViewOf (state : pages.State) (live : lifecycle.State) : Prop :=
  let rows := Pages.rows state
  V2.Pages.Ordered rows ∧
    ∀ row ∈ rows,
      (V2.Pages.terminal row.2).isSome = Publication.visible (Publication.slots live) row.1

theorem afterRetire {snapshot : pages.Registry} {live : lifecycle.State}
    (view : ViewOf snapshot.state live) {key}
    (gone : Publication.visible (Publication.slots live) key = false)
    (size : V2.Session → Nat) (after : Option String) :
    ∀ s ∈ (Pages.model size snapshot after).sessions, s.id ≠ key := by
  apply excludes view.1
  intro row mem eq
  suffices (V2.Pages.terminal row.2).isSome = false by simpa using this
  rw [view.2 row mem, eq, gone]

variable {r : Registry} {start : Nat} {xs : List Journal.Frame} {s : State}
  {ws : Journal.Subscribers} {w : Writer} {trace : List Step}

theorem lateRemoval (watch : Watching r start xs s ws w trace)
    {hidden : lifecycle.State} {session : proto.message.Session}
    (gone : Publication.visible (Publication.slots hidden) session.id = false)
    {size snapshot after} (ready : Pages.Ready size snapshot after)
    (view : ViewOf snapshot.state hidden) (limits : r.config.limits = snapshot.config.limits)
    (writer : pages.Writer) (id : Std.I64)
    (encode : Publication.Encoder) (accepts : Publication.accepts w)
    (bound : xs.length < Std.U64.max)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : ∀ n : Std.U64, n.val = xs.length + 1 →
      2 * r.config.limits.max_frame.val +
        (encode .Event 0#u32 ⟨n, .SessionRemoved session.id⟩).val.length ≤ Std.Usize.max) :
    ∃ p, pages.dispatch snapshot writer id (.List ⟨after⟩) =
        ok (.Ok (), Pages.trace writer [.Page id p]) ∧
      Pages.page p = Pages.model size snapshot after ∧
      (∀ item ∈ (Pages.page p).sessions, item.id ≠ session.id) ∧
      let reply := listed after (Journal.publicationCut r.config.limits xs) (Pages.page p)
      let m := Publication.slots hidden
      Publication.publish r m encode s ws (.SessionChanged session) = ok (none, s, ws) ∧
      ∃ n : Std.U64, n.val = reply.latest + 1 ∧
        let event := proto.message.Event.SessionRemoved session.id
        let bytes := encode .Event 0#u32 ⟨n, event⟩
        let sent := Publication.sent bytes
        ∃ t next,
          Publication.publish r m encode s ws event = ok (some ⟨⟨n, event⟩, ws.val.map sent⟩, t, next) ∧
          (sent w).id = w.id ∧ (sent w).trace.items = w.trace.items ++ [.Send bytes] ∧
          Watching r start (xs ++ [bytes]) t next (sent w)
            (trace ++ [.list reply, .event ⟨n.val, .remove session.id⟩]) := by
  obtain ⟨p, call, same, cut, current⟩ := relist watch ready limits writer id
  rw [← limits] at cut current
  obtain ⟨n, number, t, next, action, _, key, offers, post⟩ := publish current (Publication.slots hidden)
    encode (.SessionRemoved session.id) rfl accepts bound cap slots room
  refine ⟨p, call, same, ?_, Publication.suppress r _ encode ws session gone,
    n, number.trans (congrArg (· + 1) cut.symm), t, next, action, key, offers, ?_⟩
  · rw [same]
    exact afterRetire view gone size after
  · rw [List.append_assoc] at post
    exact post

end Refresh

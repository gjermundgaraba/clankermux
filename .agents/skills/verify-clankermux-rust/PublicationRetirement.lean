import Publication
import Life

open Aeneas Aeneas.Std Result entry entry.journal.publication

namespace Publication

def slots (s : lifecycle.State) : Slots runner.Entry := fun id =>
  if h : id.toByteArray.size ≤ Std.U32.max then
    match s.sessions (toStr id h) with
    | some (.Standalone t) => some (.Standalone t)
    | some (.Command t _ w) => some (.Command t () (w.at.map fun c => ⟨c.unsaved⟩))
    | none => none
  else none

theorem retirement (s : lifecycle.State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max) :
    ∃ t, lifecycle.retire s (toStr id fits) = ok (terminal (slots s id), t) ∧
      visible (slots t) id = false := by
  have view (u : lifecycle.State) :
      (terminal (slots u id)).map UScalar.val = (Life.slot (u.sessions (toStr id fits))).screen := by
    simp only [slots, dite_eq_left fits]
    rcases u.sessions (toStr id fits) with _ | (_ | _) <;> rfl
  obtain ⟨old, t, call, _, after⟩ := Life.withdraw s (toStr id fits)
  have removed : old = terminal (slots s id) := by
    apply Option.map_injective (show Function.Injective (UScalar.val : Std.U64 → Nat) from
      fun _ _ h => UScalar.eq_of_val_eq h)
    rw [view]; exact congrArg Prod.fst after
  have gone : (terminal (slots t id)).map UScalar.val = none := by
    rw [view]; exact congrArg (fun p => p.2.screen) after
  exact ⟨t, removed ▸ call, by simpa [visible] using gone⟩

theorem lateChange (s : lifecycle.State) (session : proto.message.Session)
    (fits : session.id.toByteArray.size ≤ Std.U32.max)
    (r : journal.Registry) (encode : Encoder) (ws : Journal.Subscribers) (j : journal.State) :
    ∃ t, lifecycle.retire s (toStr session.id fits) = ok (terminal (slots s session.id), t) ∧
      publish r (slots t) encode j ws (.SessionChanged session) = ok (none, j, ws) := by
  obtain ⟨t, call, gone⟩ := retirement s session.id fits
  exact ⟨t, call, suppress r _ encode ws session gone⟩

end Publication

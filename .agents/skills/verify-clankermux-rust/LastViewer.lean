import Withdrawal
import SaveTurnProof
import Shutdown

open Aeneas Aeneas.Std Result entry V2.Withdrawal

namespace Withdrawal

open V2.SaveCut

def force (stopping : Bool) (gate held : State) (same : gate.key = held.key) : Turn :=
  ⟨.force, stopping, gate, held, same⟩

def later (session : Key) :=
  ∀ (limit tick : Nat) (gate held : State) (same : gate.key = held.key)
    (current : shutdown.Session), current.session.id = session.id → gate.key = session →
    Life.terminal current.session = gate.terminal → ∀ (path : Option os.Path),
    path.isSome = !held.terminal.resident → ∀ (records : Persist.Records) (stopping : Bool),
    let turn := force stopping gate held same
    SaveTurn.gate limit stopping gate.schedule current .force =
      ok (if stopping then .skip else .enter) ∧
    SaveTurn.run limit tick turn current path records =
      ok ((if stopping then (V2.Parking.Action.skip, held) else V2.SaveCut.start held tick).map
        (SaveTurn.plan path held records) fun next => Parking.schedule limit next.schedule) ∧
    held.key = session ∧
    (ShutdownCheck.server stopping false).routine false gate.schedule.pending.isSome = ok (!stopping) ∧
    ∀ (handle : Std.U64) (lookup : ShutdownCheck.Lookup), handle.val = session.handle →
      SaveTurn.postLock limit tick turn current path records handle lookup =
        ok ((if stopping || turn.stale (SaveTurn.handles lookup) then (V2.Parking.Action.skip, held)
             else V2.SaveCut.start held tick).map
          (SaveTurn.plan path held records) fun next => Parking.schedule limit next.schedule)

theorem requested (session : Key) : later session := by
  intro limit tick gate held same current id key observed path loaded records stopping turn
  have first := SaveTurn.begin limit tick turn current observed path loaded records
  rw [SaveTurn.permission limit stopping gate current observed, first, ShutdownCheck.routine]
  refine ⟨?_, ?_, same.symm.trans key, ?_, ?_⟩ <;> try (cases stopping <;> rfl)
  intro handle lookup identity
  rw [SaveTurn.observed limit tick turn current observed (id.trans (congrArg Key.id key.symm))
    path loaded records handle (identity.trans (congrArg Key.handle key.symm)), forcedSave turn rfl]
  rfl

theorem handoff (s : pages.Session) (t : activation.Task) (handle : Nat) (resized : Bool) :
    let view := Pages.full s
    let id := t.id.val
    ∃ d u,
      t.withdraw (project s resized) = ok ((true, .Release), d) ∧
      activation.fields s t.id = ok u ∧ Pages.full u = retain view id ∧
      activation.last (observe u) = ok (requestPark view id) ∧
      (∀ limit schedule stopping,
        (do
          let active ← activation.last (observe u)
          if !active then ok false else
            let dirtyOnly ← parking.changed_only
            parking.admit (Parking.schedule limit schedule) stopping dirtyOnly) =
        ok (requestPark view id && !stopping)) ∧
      (requestPark view id → d.trace.target = none ∧ later ⟨u.id, handle⟩ ∧ u.id = s.id) := by
  intro view id
  obtain ⟨d, u, call, fields, same, _, hits, _, _, last⟩ := withdraw s t resized
  refine ⟨_, _, call, fields, same, last, ?_, ?_⟩
  · intro limit schedule stopping
    rw [Parking.detach]
    have own := ok_injective ((Withdrawal.last u).symm.trans last)
    rw [← own]
    cases h : u.body <;> simp [observe, Pages.full, h]
  · intro yes
    rw [noResize yes] at hits
    exact ⟨Option.map_eq_none_iff.mp hits, requested _, congrArg V2.Session.id same⟩

end Withdrawal

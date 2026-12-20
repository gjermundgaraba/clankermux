import Conn

open Aeneas Aeneas.Std Result gate

namespace Slots

abbrev Row := Std.U32 × Handle

def existing (c : Connection) (ch : Std.U32) :=
  (c.channels.entries.find? fun e => e.1 == ch).map Prod.snd

def withRows (c : Connection) (rows : List Row) := {c with channels := ⟨rows⟩}

def erase (c : Connection) (ch : Std.U32) :=
  withRows c (c.channels.entries.filter fun p => p.1 != ch)

def store (c : Connection) (ch : Std.U32) (h : Handle) :=
  withRows c ((ch, h) :: (erase c ch).channels.entries)

def sweep (c : Connection) :=
  withRows c (c.channels.entries.filter fun p => !p.2.task)

theorem withdraw (c : Connection) (ch : Std.U32) :
    c.withdraw ch = ok (existing c ch, erase c ch) := by
  simp [Connection.withdraw, std.collections.hash.map.HashMap.remove, existing, erase, withRows]

theorem put (c : Connection) (ch : Std.U32) (h : Handle) :
    c.restore ch h = ok (store c ch h) ∧ c.store_handle ch h = ok (store c ch h) := by
  simp [Connection.restore, Connection.store_handle, std.collections.hash.map.HashMap.insert,
    store, erase, withRows]

private abbrev predicate :=
  Connection.collect.closure.Insts.CoreOpsFunctionFnPairShared0U32Shared1HandleBool.call ()

theorem keep (p : Row) : predicate p = ok (!p.2.task) := by
  obtain ⟨k,h⟩ := p
  simp only [predicate, Connection.collect.closure.Insts.CoreOpsFunctionFnPairShared0U32Shared1HandleBool.call,
    Admission.state, bind_ok, core.cmp.PartialEq.ne.trait_default]
  rcases h with ⟨_, _, _, _, ending, done⟩
  cases done <;> cases ending <;> simp [core.cmp.PartialEq.ne.default, ChannelState.Insts.CoreCmpPartialEqChannelState.eq, ChannelState.read_discriminant]

theorem collect (c : Connection) : c.collect = ok (sweep c) := by
  have pure : ∀ xs : List Row, xs.filterMapM (fun row => do
      let accepted ← predicate row
      ok (if accepted then some row else none)) = ok (xs.filter fun p => !p.2.task) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp [keep] at ih
      cases task : p.2.task <;> simp [List.filterMapM_cons, keep, task, ih]
      change List.cons p <$> (pure (xs.filter fun p => !p.2.task) : Result _) = _
      rw [map_pure]
      rfl
  unfold Connection.collect gate.retain_table
  rw [pure, bind_ok, bind_ok]
  rfl

theorem gone (c : Connection) (ch : Std.U32) :
    existing (erase c ch) ch = none := by
  simp [existing, erase, withRows, List.find?_filter, List.find?_eq_none]

theorem targeted (c : Connection) (ch : Std.U32) (h : Handle) :
    existing (store c ch h) ch = some h ∧
    Rendezvous.slot (store c ch h) ch = some (h.id.val, Admission.handle h) ∧
    (store c ch h).handle ch = ok (if !h.task && !h.ended then some h else none) := by
  rw [Admission.onChannel]
  simp [existing, store, withRows, Rendezvous.slot, Option.filter]

theorem others (c : Connection) (ch other : Std.U32) (h : Handle) (diff : ch ≠ other) :
    existing (erase c ch) other = existing c other ∧
    existing (store c ch h) other = existing c other := by
  simp [existing, store, erase, withRows, List.find?_filter, diff]
  congr 1
  apply List.find?_congr
  intro p _
  by_cases same : p.1 = other <;> simp [same]
  exact fun eq => diff (UScalar.eq_of_val_eq eq.symm)

theorem closeTarget (c : Connection) (ch : Std.U32) :
    c.close_target ch = ok ((existing c ch).bind fun h =>
      if h.task || h.ended then none else some (h.id, h.close)) := by
  rw [Connection.close_target, Admission.onChannel, bind_ok]
  unfold existing
  cases (c.channels.entries.find? fun e => e.1 == ch).map Prod.snd with
  | none => rfl
  | some h => cases done : h.task <;> cases ended : h.ended <;> simp [Option.filter, done, ended]

theorem withdrawnClose (c : Connection) (ch : Std.U32) :
    (erase c ch).close_target ch = ok none := by
  rw [closeTarget, gone]
  rfl

end Slots

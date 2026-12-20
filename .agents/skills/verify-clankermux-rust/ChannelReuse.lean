import ChannelReserve

open Aeneas Aeneas.Std Result gate
open V2.Channels OpenProof

namespace Slots

theorem usable (c : Connection) (ch : Std.U32) (h : Handle)
    (live : h.task = false ∧ h.ended = false) :
    let active := store c ch h
    ∃ id target, active.drop_close ch = ok id ∧ id.map (·.val) = some h.id.val ∧
      active.writable ch = ok target ∧ Admission.writeTarget target =
        V2.Access.channelWrite (some (h.id.val, Admission.handle h)) := by
  intro active
  obtain ⟨id, call, actual⟩ := Rendezvous.close active ch
  obtain ⟨target, selection, owner⟩ := Admission.write active ch
  change Admission.writeTarget target = V2.Access.channelWrite (Rendezvous.slot active ch) at owner
  rw [(targeted c ch h).2.1] at actual owner
  exact ⟨id, target, call, by simpa [V2.Connection.live, Admission.handle, live] using actual,
    selection, owner⟩

theorem occupied (c : Connection) (ch : Std.U32) (h : Handle) (done : Bool)
    (live : h.task = false ∧ h.ended = false) :
    let active := store c ch h
    ∃ rest p r next, active.withdraw ch = ok (some h, rest) ∧
      prior (some h) (.Ok ()) = ok p ∧ attempt.reserve ch p = ok r ∧
      ¬r.proceed ∧ r.ended = some .ChannelInUse ∧
      rest.restore ch h = ok next ∧ existing next ch = some h ∧ next.handle ch = ok (some h) := by
  intro active
  obtain ⟨prev, rest, p, r, remove, read, run, next, commit, _⟩ := reserve active ch (.Ok ()) done
  have existsHere : existing active ch = some h := (targeted c ch h).1
  have hm : some h = prev := existsHere.symm.trans (Prod.mk.inj
    (ok_injective ((withdraw active ch).symm.trans remove))).1
  subst prev
  rw [beginStep, slotView, existsHere] at commit
  simp only [Option.map_some, Admission.handle, live, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at commit
  obtain ⟨stop, ended, _, _, _, _, same, restore⟩ := commit
  cases same
  have ready := targeted rest ch h
  rw [(put rest ch h).1] at restore
  cases ok_injective restore
  exact ⟨_, _, _, _, remove, read, run, stop, ended, (put rest ch h).1, ready.1,
    by simpa [live] using ready.2.2⟩

theorem joined (c : Connection) (ch : Std.U32) (h : Handle)
    (ending : h.ended = true ∨ h.task = true) (sent : core.result.Result Unit Unit) :
    let priorSlot := store c ch h
    ∃ rest p r, priorSlot.withdraw ch = ok (some h, rest) ∧
      prior (some h) sent = ok p ∧ attempt.reserve ch p = ok r ∧ r.joined ∧
      existing rest ch = none ∧
      ∀ done, ∃ next, commit rest ch (some h) r done next
        (if done then .vacant else .joining) ∧
        view next = if done then retain (view rest) else view rest := by
  intro priorSlot
  obtain ⟨prev, rest, remove, _, _, gone⟩ := removed priorSlot ch
  have hm : some h = prev := (targeted c ch h).1.symm.trans (Prod.mk.inj
    (ok_injective ((withdraw priorSlot ch).symm.trans remove))).1
  subst prev
  obtain ⟨p, read, run⟩ := channel (some h) ch sent
  have released : V2.Opening.slot ((some h).map Admission.handle) = .join := by
    rcases ending with ended | finished <;> simp_all [V2.Opening.slot, Admission.handle]
  rw [released] at run
  refine ⟨rest, p, _, remove, read, run, rfl, gone, ?_⟩
  intro done
  cases done with
  | false => exact ⟨rest, ⟨rfl, by simp, rfl⟩, rfl⟩
  | true => exact ⟨_, ⟨rfl, by simp, collect rest⟩, retained rest⟩

end Slots

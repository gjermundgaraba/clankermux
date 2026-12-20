import ChannelRows
import Offer
import RegistryIds

open Aeneas Aeneas.Std Result gate
open V2.Channels OpenProof

namespace Slots

theorem issued {n id} (claimed : RegistryIds.After n id)
    (c : Connection) (e : Epoch) (ch : Std.U32) (h : opened.Handle) (same : h.id = id) :
    let i : Instance := ⟨e, ch.bv, n⟩
    let signal := Admission.handle (channelHandle h)
    ∃ next, opened.finish ch (.Ok h) = ok (.Insert ch h) ∧
      c.store_handle ch (channelHandle h) = ok next ∧
      view next = finishStep (view c) ch.bv (some (i.publicId, signal)) ∧
      Rendezvous.slot next ch = some (i.publicId, signal) ∧
      next.access = c.access ∧ next.hello = c.hello ∧ next.subscribed = c.subscribed ∧
      (∀ other, ch ≠ other → existing next other = existing c other) := by
  intro i signal
  have code : i.publicId = (channelHandle h).id.val := by
    rw [channelHandle, same]
    exact (RegistryIds.index claimed).symm
  rw [code]
  exact ⟨_, rfl, (put c ch (channelHandle h)).2, used c ch (channelHandle h),
    (targeted c ch (channelHandle h)).2.1, rfl, rfl, rfl,
    fun other ne => (others c ch other (channelHandle h) ne).2⟩

theorem installedClose {c next : Connection} {ch : Std.U32} {h : opened.Handle}
    (put : c.store_handle ch (channelHandle h) = ok next) :
    next.close_target ch = ok (if h.task || h.ended then none else some (h.id, h.close)) ∧
    ∀ other, ch ≠ other → next.close_target other = c.close_target other := by
  have eq := ok_injective ((Slots.put c ch (channelHandle h)).2.symm.trans put)
  subst next
  constructor
  · rw [closeTarget, (targeted c ch (channelHandle h)).1]
    rfl
  · intro other ne
    rw [closeTarget, closeTarget, (others c ch other (channelHandle h) ne).2]

theorem refused (c : Connection) (ch : Std.U32) (code : gate.proto.message.ErrorCode) (message : String) :
    opened.finish ch (.Err (code, message)) = ok (.Error ch code message) ∧
    finishStep (view c) ch.bv none = view c :=
  ⟨rfl, rfl⟩

end Slots

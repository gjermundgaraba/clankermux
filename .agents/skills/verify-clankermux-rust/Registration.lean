import V2.Registration
import PagesObservation
import RegistryIds

open Aeneas Aeneas.Std Result entry proto.message
open V2.Opening
namespace OpenProof

theorem clientText (sane : String) (small : sane.utf8ByteSize ≤ Std.U32.max) :
    ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sane = ok s ∧
      opening.client_text s = ok (V2.Opening.clientText sane) := by
  obtain ⟨s, call, same⟩ := Pages.deref sane small
  have limit : opening.CLIENT_TEXT.val = 32 := by rw [opening.CLIENT_TEXT]; rfl
  refine ⟨s, call, ?_⟩
  simp [opening.client_text, opening.printable, same, Pages.truncate _ _ ((replacement sane).trans small),
    limit, V2.Opening.clientText]

theorem inserted (s : pages.Session) (p : Open) (peer : ClientPeer)
    {n id} (reservation : RegistryIds.After n id) (time : String) (sender : Std.U64)
    (space : s.attached.val.length < Std.Usize.max)
    (sane : peer.name.utf8ByteSize ≤ Std.U32.max) (version : peer.version.utf8ByteSize ≤ Std.U32.max) :
    let info := register (Registry.reservation n) ⟨peer.name, peer.version⟩ p.read_only time
    ∃ u a, gate.registry_ids.allocate id = ok id ∧
      opening.register s id p peer time sender false = ok ((id, sender, false), u) ∧ u.id = s.id ∧
      u.attached.val = s.attached.val ++ [a] ∧ a.id = id ∧
      Pages.attachment (Pages.viewer a) = info ∧
      (Pages.full u).attachments = (Pages.full s).attachments ++ [info] := by
  obtain ⟨sn, dn, cn⟩ := clientText _ sane
  obtain ⟨sv, dv, cv⟩ := clientText _ version
  let row : pages.Attachment := ⟨id, ⟨V2.Opening.clientText peer.name, V2.Opening.clientText peer.version⟩,
    p.read_only, none, time, none⟩
  obtain ⟨rows, added, eq⟩ := specResult (s.attached.push_spec row space)
  obtain ⟨reserve, index, _⟩ := RegistryIds.step reservation
  refine ⟨{s with attached := rows}, row, reserve, ?_, rfl, eq, rfl, ?_, ?_⟩
  · simp only [opening.register, dn, cn, dv, cv, opening.Sender.downgrade, core.clone.impls.CloneBool.clone, lift, bind_ok]
    change (s.attached.push row >>= _) = _
    simp [added]
  · rw [← index]; rfl
  · simp [Pages.full, row, eq, register, Pages.peer, index]

theorem registered {s : pages.Session} (valid : Pages.Valid s) {id p peer clock sender u}
    (call : opening.register s id p peer clock sender false = ok ((id,sender,false), u)) :
    u.body = s.body ∧ u.exited_at = s.exited_at ∧ u.id = s.id ∧ Pages.Valid u := by
  unfold opening.register at call
  repeat
    obtain ⟨_, _, call⟩ := success.mp call
  cases ok_injective call
  exact ⟨rfl, rfl, rfl, valid.titleLen, valid.pathLen, valid.ring, valid.offset⟩

end OpenProof

import Inbound
import AttachmentEnd

open Aeneas Aeneas.Std Result entry
open V2.Opening
namespace OpenProof

theorem printable (text : String) (fits : text.utf8ByteSize ≤ Std.U32.max) :
    ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok s ∧
      opening.printable s = closing.session.printable s ∧
      closing.session.printable s = ok (V2.AttachmentEnd.printable text) ∧
      opening.client_text s = ok (V2.Opening.clientText text) := by
  obtain ⟨s, borrowed, valid⟩ := Pages.deref text fits
  obtain ⟨t, same, applied⟩ := clientText text fits
  cases ok_injective (same.symm.trans borrowed)
  refine ⟨_, borrowed, ?_, ?_, applied⟩ <;>
    rw [AttachmentEnd.cleaned, valid]
  simp [entry.opening.printable, valid]

end OpenProof

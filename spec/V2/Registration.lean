import V2.PagesSession
import V2.PagesText
import V2.AttachmentEnd

namespace V2.Opening

open AttachmentEnd

def clientText (s : String) : String := truncate (printable s) 32

theorem textBound (s : String) : (clientText s).utf8ByteSize ≤ 32 := truncate_le ..

private theorem cleanBytes (cs : List Char) :
    (String.ofList (cs.map clean)).utf8ByteSize ≤ (String.ofList cs).utf8ByteSize := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have one (x : Char) (xs : List Char) :
        String.ofList (x :: xs) = String.singleton x ++ String.ofList xs :=
      by apply String.toList_injective; simp
    simp only [List.map_cons, one, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    apply Nat.add_le_add _ ih
    unfold clean
    split
    · exact c.utf8Size_pos
    · exact Nat.le_refl _

theorem replacement (s : String) : (printable s).utf8ByteSize ≤ s.utf8ByteSize := by
  simpa [printable] using cleanBytes s.toList

def register (id : Nat) (peer : Connection.Peer) (readOnly : Bool) (stamp : String) :
    AttachmentInfo := ⟨id, ⟨clientText peer.name, clientText peer.version⟩, readOnly, none, stamp, none⟩

theorem exampleText :
    clientText "aaaaaaaabbbbbbbbccccccccdddddd\n𝄞" =
      "aaaaaaaabbbbbbbbccccccccdddddd?" := by decide

end V2.Opening

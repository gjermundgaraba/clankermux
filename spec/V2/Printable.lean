module
@[expose] public section
namespace V2.AttachmentEnd

def clean (c : Char) : Char :=
  if c.toNat < 32 ∨ (127 ≤ c.toNat ∧ c.toNat < 160) then '?' else c

def printable (s : String) : String := String.ofList (s.toList.map clean)
end V2.AttachmentEnd

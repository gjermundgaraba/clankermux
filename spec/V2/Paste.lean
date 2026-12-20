import V2.Send

namespace V2.Send

def pasteByte (bracketed : Bool) (b : UInt8) : UInt8 :=
  if ([0,3,4,5,8,15,17,18,19,21,22,23,26,27,28,127] : List UInt8).contains b then 32
  else if !bracketed && b == 10 then 13 else b

def pasted (bytes : List UInt8) (bracketed : Bool) : List UInt8 :=
  let body := bytes.map (pasteByte bracketed)
  if bracketed then [27,91,50,48,48,126] ++ body ++ [27,91,50,48,49,126] else body

theorem embeddedEnd :
    pasted [0,27,91,50,48,49,126,127,10] false = [32,32,91,50,48,49,126,32,13] ∧
    pasted [0,27,91,50,48,49,126,127,10] true =
      [27,91,50,48,48,126,32,32,91,50,48,49,126,32,10,27,91,50,48,49,126] := by
  exact ⟨rfl, rfl⟩

theorem pasteLength (bytes : List UInt8) (bracketed : Bool) :
    (pasted bytes bracketed).length = bytes.length + (if bracketed then 12 else 0) := by
  cases bracketed <;> simp [pasted] <;> omega

theorem bytesMode (e : Encoder K) (bytes : List UInt8)
    (ffi : e.paste bytes (e.mode2004.getD false) = some (pasted bytes (e.mode2004.getD false))) :
    encode e false (.bytes bytes) = some bytes ∧
    encode e true (.bytes bytes) = some (pasted bytes (e.mode2004.getD false)) :=
  ⟨rfl,ffi⟩

end V2.Send

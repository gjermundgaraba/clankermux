module
public import V2.Wire
@[expose] public section

namespace V2

def offsetBytes (x : BitVec 64) : WireBytes :=
  [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8,
   x.extractLsb' 32 8, x.extractLsb' 40 8, x.extractLsb' 48 8, x.extractLsb' 56 8]

def parseOutput : WireBytes → Option (BitVec 64 × WireBytes)
  | a :: b :: c :: d :: e :: f :: g :: h :: body =>
    some (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a, body)
  | _ => none

theorem offsetLength (x : BitVec 64) : (offsetBytes x).length = outputOffsetLen := rfl

theorem offsetRoundTrip (x : BitVec 64) (body : WireBytes) :
    parseOutput (offsetBytes x ++ body) = some (x, body) := by
  simp [offsetBytes, parseOutput]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem offsetInverse (a b c d e f g h : BitVec 8) :
    offsetBytes (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a) = [a, b, c, d, e, f, g, h] := by
  unfold offsetBytes
  repeat first | rw [BitVec.extractLsb'_append_eq_right] | rw [BitVec.extractLsb'_append_eq_left] |
    rw [BitVec.extractLsb'_append_eq_of_le (by decide)]

theorem shortOutput (xs : WireBytes) (size : xs.length < outputOffsetLen) :
    parseOutput xs = none := by
  unfold outputOffsetLen at size
  unfold parseOutput
  split <;> first | rfl | simp at size; omega

end V2

module
public import Init
@[expose] public section

namespace V2

def secondByte (lead next : UInt8) : Bool :=
  match lead with
  | 0xe0 => 0xa0 ≤ next && next ≤ 0xbf
  | 0xed => 0x80 ≤ next && next ≤ 0x9f
  | 0xf0 => 0x90 ≤ next && next ≤ 0xbf
  | 0xf4 => 0x80 ≤ next && next ≤ 0x8f
  | _ => 0xe1 ≤ lead && lead ≤ 0xf3 && next.isUTF8ContinuationByte

def extraBytes (b : ByteArray) (i : Nat) : Nat :=
  if h : i + 1 < b.size then
    if secondByte b[i] b[i + 1] then
      if j : i + 2 < b.size then
        if 0xf0 ≤ b[i] && b[i + 2].isUTF8ContinuationByte then 2 else 1
      else 1
    else 0
  else 0

def lossy (bytes : List UInt8) : String :=
  go bytes.toByteArray 0 ""
where
  go (b : ByteArray) (i : Nat) (acc : String) : String :=
    if i < b.size then
      match b.utf8DecodeChar? i with
      | some ch =>
        have := ch.utf8Size_pos
        go b (i + ch.utf8Size) (acc.push ch)
      | none => go b (i + 1 + extraBytes b i) (acc.push '�')
    else acc
  termination_by b.size - i

theorem damagedText :
    lossy [0x61,0xe0,0x80,0x80,0x62,0xe2,0x82,0x63,0xc2,0x85] = "a���b�c\u0085" := by
  decide +kernel

private theorem validSuffix (xs : List Char) (before : ByteArray) (acc : String) :
    lossy.go (before ++ xs.utf8Encode) before.size acc = acc ++ String.ofList xs := by
  induction xs generalizing before acc with
  | nil =>
    rw [lossy.go]
    simp
  | cons c cs ih =>
    let first := [c].utf8Encode
    have size : first.size = c.utf8Size := by simp [first, List.utf8Encode_singleton]
    rw [List.utf8Encode_cons]
    have fits : before.size < (before ++ (first ++ cs.utf8Encode)).size := by
      simp only [ByteArray.size_append, size]
      have := c.utf8Size_pos
      omega
    have decode : (before ++ (first ++ cs.utf8Encode)).utf8DecodeChar? before.size = some c := by
      rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract,
        ByteArray.extract_append_eq_right rfl (by simp)]
      simp [first]
    rw [lossy.go, ite_eq_left fits, decode]
    have h := ih (before ++ first) (acc.push c)
    rw [ByteArray.append_assoc, ByteArray.size_append, size] at h
    simpa [String.ofList_cons, String.push_eq_append, -String.append_singleton, String.append_assoc] using h

theorem validText (s : String) : lossy s.toByteArray.data.toList = s := by
  have h := validSuffix s.toList ByteArray.empty ""
  have same : s.toByteArray.data.toList.toByteArray = s.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp
  simpa [lossy, same] using h

end V2

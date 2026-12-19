namespace V2.Base64

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

private def digit (n : Nat) : Char := alphabet[n % 64]'(Nat.mod_lt _ (by decide))

private def value (c : Char) : Nat := alphabet.idxOf c

private def chars : List UInt8 → List Char
  | [] => []
  | [a] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16), '=', '=']
  | [a, b] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16 + b.toNat / 16),
      digit (b.toNat % 16 * 4), '=']
  | a :: b :: c :: rest =>
    digit (a.toNat / 4) :: digit (a.toNat % 4 * 16 + b.toNat / 16) ::
    digit (b.toNat % 16 * 4 + c.toNat / 64) :: digit (c.toNat % 64) :: chars rest

def encode (bytes : List UInt8) : String := String.ofList (chars bytes)

private def unpack : List Char → List UInt8
  | a :: b :: c :: d :: rest =>
    let x := UInt8.ofNat (value a * 4 + value b / 16)
    let y := UInt8.ofNat (value b % 16 * 16 + value c / 4)
    let z := UInt8.ofNat (value c % 4 * 64 + value d)
    if c = '=' then [x] else if d = '=' then [x, y] else x :: y :: z :: unpack rest
  | _ => []

def decode? (s : String) : Option (List UInt8) :=
  let bytes := unpack s.toList
  if s = encode bytes then some bytes else none

private theorem digits (n : Nat) :
    value (digit n) = n % 64 ∧ digit n ≠ '=' ∧ (digit n).utf8Size = 1 := by
  have table : ∀ i : Fin 64, value alphabet[i.val] = i.val ∧
      alphabet[i.val] ≠ '=' ∧ alphabet[i.val].utf8Size = 1 := by decide +kernel
  exact table ⟨n % 64, Nat.mod_lt _ (by decide)⟩

private theorem value_digit (n : Nat) (h : n < 64) : value (digit n) = n :=
  (digits n).1.trans (Nat.mod_eq_of_lt h)

private theorem ofNat_eq {n : Nat} {b : UInt8} (h : n = b.toNat) : UInt8.ofNat n = b := by
  rw [h, UInt8.ofNat_toNat]

private theorem unpack_chars (bytes : List UInt8) : unpack (chars bytes) = bytes := by
  fun_induction chars <;>
    simp only [unpack, fun n => (digits n).2.1, ite_false, ite_true, List.cons.injEq,
      and_true, *] <;>
    (repeat' apply And.intro) <;>
    apply ofNat_eq <;> grind [UInt8.toNat_lt, value_digit]

theorem decode_encode (bytes : List UInt8) : decode? (encode bytes) = some bytes := by
  simp [decode?, encode, unpack_chars]

theorem decode_iff {s : String} {bytes : List UInt8} :
    decode? s = some bytes ↔ s = encode bytes := by
  constructor
  · unfold decode?
    dsimp
    split
    · intro h
      cases h
      assumption
    · simp
  · rintro rfl
    exact decode_encode bytes

theorem encode_length (bytes : List UInt8) :
    (encode bytes).length = 4 * ((bytes.length + 2) / 3) := by
  simp only [encode, String.length_ofList]
  fun_induction chars <;> simp <;> omega

theorem encode_utf8ByteSize (bytes : List UInt8) :
    (encode bytes).utf8ByteSize = 4 * ((bytes.length + 2) / 3) := by
  have pad : '='.utf8Size = 1 := rfl
  unfold encode
  fun_induction chars <;>
    simp only [List.length_cons, List.length_nil, String.ofList_cons,
      String.utf8ByteSize_append, String.utf8ByteSize_singleton, fun n => (digits n).2.2,
      pad, String.ofList_nil, String.utf8ByteSize_empty] <;> omega

def padding (n : Nat) : Nat := (3 - n % 3) % 3

theorem encode_padding (bytes : List UInt8) :
    ∃ data, '=' ∉ data ∧ (encode bytes).toList = data ++ List.replicate (padding bytes.length) '=' := by
  simp only [encode, String.toList_ofList]
  fun_induction chars with
  | case1 => exact ⟨[], by simp, rfl⟩
  | case2 =>
    refine ⟨[_, _], ?_, rfl⟩
    simp [eq_comm (a := '='), fun n => (digits n).2.1]
  | case3 =>
    refine ⟨[_, _, _], ?_, rfl⟩
    simp [eq_comm (a := '='), fun n => (digits n).2.1]
  | case4 a b c rest ih =>
    obtain ⟨data, valid, eq⟩ := ih
    have same : padding (a :: b :: c :: rest).length = padding rest.length := by
      simp [padding]; omega
    rw [same, eq]
    refine ⟨_ :: _ :: _ :: _ :: data, ?_, rfl⟩
    simp [valid, eq_comm (a := '='), fun n => (digits n).2.1]

theorem examples :
    encode [] = "" ∧
    encode [0] = "AA==" ∧
    encode [251, 255] = "+/8=" ∧
    decode? "Zm9vYg==" = some [102, 111, 111, 98] := by decide +kernel

theorem rejects :
    decode? "AB==" = none ∧ decode? "+/9=" = none ∧
    decode? "AA" = none ∧ decode? "AA=" = none ∧ decode? "AA===" = none ∧
    decode? "AA==AAAA" = none ∧ decode? "-_8=" = none ∧ decode? "AA==\n" = none := by
  decide +kernel

end V2.Base64

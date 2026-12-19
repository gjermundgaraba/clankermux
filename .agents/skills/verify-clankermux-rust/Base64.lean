import B64.Funs
import V2.Base64

open Aeneas Aeneas.Std Result base64
namespace Base64

private theorem checked (x : Nat) :
    Option.ofResult (UScalar.tryMk .Usize x) = UScalar.tryMkOpt .Usize x := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt .Usize x <;> simp [Option.ofResult]

private theorem checked_add (a b : Std.Usize) :
    Usize.checked_add a b = UScalar.tryMkOpt .Usize (a.val + b.val) :=
  checked _

theorem config :
    engine.general_purpose.PAD = ok ⟨true, false, .RequireCanonical⟩ ∧
      alphabet.PADDING_SYMBOL = 61#u8 := by
  unfold engine.general_purpose.PAD alphabet.PADDING_SYMBOL
  exact ⟨rfl, rfl⟩

theorem size (n : Std.Usize) :
    encode.encoded_len n true = ok (UScalar.tryMkOpt .Usize (4 * ((n.val + 2) / 3))) := by
  obtain ⟨q, div, hq⟩ := UScalar.div_spec n (y := 3#usize) (by scalar_tac)
  have rem := UScalar.rem_spec n (y := 3#usize) (by scalar_tac)
  cases eq : n % 3#usize <;> simp [eq] at rem
  simp [encode.encoded_len, eq, div, Usize.checked_mul, core.num.checked_mul_UScalar, UScalar.mul,
    checked, checked_add, lift, UScalar.tryMkOpt] at *
  split_ifs <;> simp_all
  all_goals first
    | omega
    | exact ⟨by omega, UScalar.eq_of_val_eq (by simp; omega)⟩
    | apply UScalar.eq_of_val_eq; simp; omega

theorem byteSize (n : Std.Usize) (bytes : List UInt8) (h : n.val = bytes.length) :
    encode.encoded_len n true = ok (UScalar.tryMkOpt .Usize (V2.Base64.encode bytes).utf8ByteSize) := by
  rw [size, h, V2.Base64.encode_utf8ByteSize]

private theorem fill (i n : Std.Usize) (s : Slice Std.U8) (len : s.val.length = n.val)
    (prev : ∀ j < i.val, s.val[j]? = some 61#u8) :
    ∃ t, encode.add_padding_loop ⟨i, n⟩ 61#u8 s = ok t ∧
      t.val = List.replicate n.val 61#u8 := by
  rw [encode.add_padding_loop, loop.eq_def]
  have next := core.iter.range.IteratorRange.next_Usize_spec ⟨i, n⟩
  cases eq : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, n⟩ <;>
    simp [eq] at next
  rename_i p
  obtain ⟨o, k, m⟩ := p
  by_cases more : i.val < n.val
  · simp [more] at next
    have upd := Slice.update_spec s i 61#u8 (by simpa [len] using more)
    cases hu : Slice.update s i 61#u8 <;> simp [hu] at upd
    obtain ⟨rfl, step, rfl⟩ := next
    subst_vars
    have turn : encode.add_padding_loop.body 61#u8 ⟨i, m⟩ s =
        ok (.cont (⟨k, m⟩, s.set i 61#u8)) := by
      simp [encode.add_padding_loop.body, eq, alphabet.Symbol.as_u8, hu]
    simp [turn]
    refine fill k m (s.set i 61#u8) ?_ ?_
    · simp [Slice.set, Slice.setAtNat, len]
    · intro j hj
      by_cases h : i.val = j
      · subst j; simp [Slice.set, Slice.setAtNat, len, more]
      · simp [Slice.set, Slice.setAtNat, h, prev j (by omega)]
  · simp [more] at next
    obtain ⟨rfl, rfl, rfl⟩ := next
    refine ⟨s, ?_, List.ext_getElem (by simp [len]) ?_⟩
    · simp [encode.add_padding_loop.body, eq]
    · intro j hj _
      have he := prev j (by omega)
      simpa [hj] using he
termination_by n.val - i.val
decreasing_by omega

theorem padding (bytes : List UInt8) (written : Std.Usize) (out : Slice Std.U8)
    (size : written.val + out.val.length = (V2.Base64.encode bytes).utf8ByteSize)
    (space : out.val.length = V2.Base64.padding bytes.length) :
    ∃ n t, encode.add_padding written alphabet.PADDING_SYMBOL out = ok (n, t) ∧
      n.val = V2.Base64.padding bytes.length ∧ t.val = List.replicate n.val 61#u8 := by
  rw [V2.Base64.encode_utf8ByteSize] at size
  have rem := UScalar.rem_spec written (y := 4#usize) (by scalar_tac)
  cases er : written % 4#usize <;> simp [er] at rem
  rename_i r
  have sub := UScalar.sub_spec (x := 4#usize) (y := r) (by simp; omega)
  cases es : 4#usize - r <;> simp [es] at sub
  rename_i s
  have count := UScalar.rem_spec s (y := 4#usize) (by scalar_tac)
  cases ec : s % 4#usize <;> simp [ec] at count
  rename_i n
  have len : out.val.length = n.val := by unfold V2.Base64.padding at space; omega
  obtain ⟨t, eq, all⟩ := fill 0#usize n out len (by simp)
  exact ⟨n, t, by simp [encode.add_padding, config.2, er, es, ec, eq], len.symm.trans space, all⟩

theorem oneByte :
    encode.encoded_len 1#usize true = ok (some 4#usize) ∧
    ∃ n t, encode.add_padding 2#usize alphabet.PADDING_SYMBOL
      (Slice.from [0#u8, 0#u8] (by scalar_tac)) = ok (n, t) ∧
      n.val = 2 ∧ t.val = [61#u8, 61#u8] := by
  constructor
  · rw [size]
    simp [UScalar.tryMkOpt]
    scalar_tac
  · obtain ⟨n, t, eq, cnt, val⟩ := padding [0] 2#usize
      (Slice.from [0#u8, 0#u8] (by scalar_tac)) (by rw [V2.Base64.encode_utf8ByteSize]; simp) rfl
    exact ⟨n, t, eq, cnt, by rw [val, cnt]; rfl⟩

theorem overflow : ∃ n, encode.encoded_len n true = ok none := by
  have lower : 4 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  refine ⟨UScalar.ofNatCore (2 ^ UScalarTy.Usize.numBits - 1) (by omega), ?_⟩
  rw [size]
  simp [UScalar.tryMkOpt] at lower ⊢
  omega

end Base64

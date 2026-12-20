module
@[expose] public section
namespace V2

def fitting : List Char → Nat → List Char
  | [], _ => []
  | c :: cs, n => if c.utf8Size ≤ n then c :: fitting cs (n - c.utf8Size) else []

def truncate (text : String) (max : Nat) := String.ofList (fitting text.toList max)

theorem fitting_le (cs : List Char) (n : Nat) :
    (String.ofList (fitting cs n)).utf8ByteSize ≤ n := by
  induction cs generalizing n with
  | nil => simp [fitting]
  | cons c cs ih =>
    simp only [fitting]
    split
    · rw [show ∀ xs, String.ofList (c :: xs) = String.singleton c ++ String.ofList xs from
        fun xs => by apply String.toList_injective; simp]
      simp only [String.utf8ByteSize_append, String.utf8ByteSize_singleton]
      have := ih (n - c.utf8Size)
      omega
    · simp

theorem truncate_le (text : String) (max : Nat) :
    (truncate text max).utf8ByteSize ≤ max := fitting_le ..

theorem maximal (cs : List Char) (n : Nat) :
    fitting cs n <+: cs ∧ ∀ xs, xs <+: cs → (String.ofList xs).utf8ByteSize ≤ n →
      xs <+: fitting cs n := by
  induction cs generalizing n with
  | nil => simp [fitting]
  | cons c cs ih =>
    specialize ih (n - c.utf8Size)
    constructor
    · simp only [fitting]
      split
      · simpa using ih.1
      · simp
    · rintro (_|⟨d, ds⟩) hp hs
      · simp
      simp only [List.cons_prefix_cons] at hp
      obtain ⟨heq, hp⟩ := hp
      subst d
      rw [show String.ofList (c :: ds) = String.singleton c ++ String.ofList ds by
        apply String.toList_injective; simp,
        String.utf8ByteSize_append, String.utf8ByteSize_singleton] at hs
      simpa [fitting, show c.utf8Size ≤ n by omega] using ih.2 ds hp (by omega)

end V2

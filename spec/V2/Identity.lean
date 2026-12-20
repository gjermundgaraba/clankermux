import V2.Journal

namespace V2.Identity

def hex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def uuid (s : String) : Bool :=
  s.utf8ByteSize == 36 && s.toList.zipIdx.all fun (c, i) =>
    if [8,13,18,23].contains i then c == '-' else hex c

def v4 (s : String) : Bool :=
  uuid s && s.toList[14]? == some '4' &&
    ['8','9','a','b'].any (fun c => s.toList[19]? == some c) &&
    s.toList.all (fun c => !c.isUpper)

theorem spelling (s : String) (h : v4 s) : uuid s ∧ s.utf8ByteSize = 36 := by
  simp only [v4, Bool.and_eq_true] at h
  have good := h.1.1.1
  refine ⟨good, ?_⟩
  simp [uuid] at good
  exact good.1

structure Disk where
  loaded : List String
  skipped : List String
  logs : List String
  markers : List String

def Disk.keys (d : Disk) := d.loaded ++ d.skipped ++ d.logs ++ d.markers

def Valid (past : List String) : Prop :=
  past.Nodup ∧ ∀ s ∈ past, uuid s

def Assigns (prior protectedNames : List String) : List String → Prop
  | [] => True
  | s :: rest => uuid s ∧ s ∉ prior ∧ s ∉ protectedNames ∧ Assigns (s :: prior) protectedNames rest

theorem nonreuse (prior reserved names : List String) (h : Valid prior) :
    Assigns prior reserved names ↔
      Valid (names.reverse ++ prior) ∧ ∀ x ∈ names, x ∉ reserved := by
  induction names generalizing prior with
  | nil => simp [Assigns, h]
  | cons s rest ih =>
    rw [Assigns, List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨good, fresh, free, more⟩
      have valid : Valid (s :: prior) := by simp [Valid, fresh, good, h.1]; exact h.2
      obtain ⟨all, avoided⟩ := (ih _ valid).mp more
      exact ⟨all, by simp [free]; exact avoided⟩
    · rintro ⟨⟨unique, well⟩, avoided⟩
      have valid : Valid (s :: prior) :=
        ⟨(List.nodup_append.mp unique).2.1, fun x hx => well x (List.mem_append_right _ hx)⟩
      exact ⟨valid.2 s (by simp), (List.nodup_cons.mp valid.1).1, avoided s (by simp),
        (ih _ valid).mpr ⟨⟨unique, well⟩, fun x hx => avoided x (by simp [hx])⟩⟩

theorem restart (previous epoch : String) (prior : List String)
    (old : previous ∈ prior) (newStart : Assigns prior [] [epoch]) (cut : Journal.Cut) (after : Nat) :
    Journal.subscribe cut epoch false (some after) (some previous) = .gap :=
  Journal.restart cut (fun (eq : previous = epoch) => newStart.2.1 (eq ▸ old)) after

theorem separate (d : Disk) (prior : List String) (s : String)
    (h : Assigns prior d.keys [s]) :
    s ∉ prior ∧ s ∉ d.loaded ∧ s ∉ d.skipped ∧ s ∉ d.logs ∧ s ∉ d.markers := by
  simpa [Disk.keys, and_assoc] using And.intro h.2.1 h.2.2.1

theorem continued (prior used later : List String) (d e : Disk)
    (first : Assigns prior d.keys used) (next : Assigns (used.reverse ++ prior) e.keys later)
    (h : Valid prior) : Valid ((used ++ later).reverse ++ prior) := by
  have before := ((nonreuse _ _ _ h).mp first).1
  simpa using ((nonreuse _ _ _ before).mp next).1

theorem malformed :
    ¬uuid "not-a-uuid" ∧ ¬uuid "01234567x89ab-4cde-8012-3456789abcde" ∧
    ¬v4 "01234567-89ab-1cde-8012-3456789abcde" ∧
    ¬v4 "01234567-89ab-4cde-0012-3456789abcde" := by
  decide +kernel

theorem repeated :
    let a := "01234567-89ab-4cde-8012-3456789abcde"
    let b := "fedcba98-7654-4321-bfed-cba987654321"
    v4 a ∧ v4 b ∧ Assigns [a] [a] [b] ∧ ¬Assigns [a] [] [a] ∧
      ¬Assigns [] [a] [a] ∧ ¬Assigns [] [] [a,a] ∧
      Journal.subscribe ⟨1,0⟩ a false (some 0) (some a) = .resume 0 := by
  dsimp only
  have ha : v4 "01234567-89ab-4cde-8012-3456789abcde" := by decide +kernel
  have hb : v4 "fedcba98-7654-4321-bfed-cba987654321" := by decide +kernel
  exact ⟨ha, hb, ⟨(spelling _ hb).1, by decide, by decide, trivial⟩,
    by simp [Assigns], by simp [Assigns], by simp [Assigns], by simp [Journal.subscribe]⟩

end V2.Identity

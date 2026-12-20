import V2.Pages
import V2.Json
import V2.Limits

namespace V2.Pages

abbrev Codec := Session → Json

def encoded (codec : Codec) (s : Session) := (codec s).bytes

def joined (codec : Codec) (xs : List Session) :=
  String.intercalate "," (xs.map fun s => (codec s).compact)

theorem joinedCharge (codec : Codec) (xs : List Session) :
    (joined codec xs).utf8ByteSize + (if xs.isEmpty then 0 else 1) =
      charge (encoded codec) xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases xs with
    | nil => simp [joined, charge, encoded, Json.bytes]
    | cons t ys =>
      simp only [joined, List.map_cons, String.intercalate_cons_cons, String.utf8ByteSize_append,
        List.isEmpty_cons, Bool.false_eq_true, ite_false] at ih ⊢
      change _ + 1 + _ + 1 = encoded codec s + 1 + charge (encoded codec) (t :: ys)
      rw [← ih]
      unfold encoded Json.bytes
      omega

def continuation : Option String → String
  | none => ""
  | some id => ",\"next\":" ++ Json.quoted id

def cursors : Option (Nat × Nat) → String
  | none => ""
  | some (oldest, latest) => ",\"oldest\":" ++ toString oldest ++ ",\"latest\":" ++ toString latest

def payload (codec : Codec) (page : Page) (request : Int) (cut : Option (Nat × Nat)) :=
  "{\"id\":" ++ toString request ++ ",\"result\":{\"sessions\":[" ++ joined codec page.sessions ++
  "]" ++ continuation page.next ++ cursors cut ++ "}}"

structure Envelope (page : Page) (request : Int) (cut : Option (Nat × Nat)) : Prop where
  requestWidth : (toString request).utf8ByteSize ≤ 20
  uuid : ∀ id, page.next = some id → id.utf8ByteSize ≤ 36
  counters : ∀ a b, cut = some (a, b) →
    (toString a).utf8ByteSize ≤ 20 ∧ (toString b).utf8ByteSize ≤ 20

theorem envelope (codec : Codec) {page request cut} (h : Envelope page request cut) :
    (payload codec page request cut).utf8ByteSize ≤ charge (encoded codec) page.sessions + 4096 := by
  have n : (continuation page.next).utf8ByteSize ≤ 226 := by
    cases e : page.next with
    | none => decide
    | some id =>
      have := h.uuid id e
      have cap := (Json.textBounds id).2
      have cost := Json.stringCost id
      simp only [Json.bytes, Json.compact, Json.stringBytes] at cost
      rw [continuation, String.utf8ByteSize_append, cost]
      change 8 + _ ≤ _
      omega
  have c : (cursors cut).utf8ByteSize ≤ 60 := by
    cases e : cut with
    | none => decide
    | some pair =>
      obtain ⟨a, b⟩ := pair
      have := h.counters a b e
      simp only [cursors, String.utf8ByteSize_append]
      change 10 + _ + 10 + _ ≤ _
      omega
  simp only [payload, String.utf8ByteSize_append]
  change 6 + _ + 23 + _ + 1 + _ + _ + 2 ≤ _
  have := joinedCharge codec page.sessions
  have := h.requestWidth
  omega

theorem frame {codec : Codec} {count budget xs p request cut}
    (h : Best (encoded codec) count budget xs p) (env : Envelope p request cut)
    (first : ∀ x ys, xs = x :: ys → encoded codec x + 1 ≤ budget) :
    (payload codec p request cut).utf8ByteSize ≤ budget + 4096 := by
  refine Nat.le_trans (envelope codec env) (Nat.add_le_add_right ?_ _)
  obtain ⟨fitsPage, rest, split, _⟩ := h
  simp [fits] at fitsPage
  rcases fitsPage.2 with one | small
  · cases eq : p.sessions with
    | nil => simp [charge]
    | cons x tail =>
      simp [eq] at one
      subst tail
      simpa [charge] using first x rest (by simp [split, eq])
  · exact small

theorem firstException (size : Session → Nat) (count budget : Nat) (x : Session)
    (positive : count > 0) (large : budget < size x + 1) (tail : List Session) :
    fill size count budget [] (x :: tail) = finish [x] (!tail.isEmpty) := by
  have first : fits size count budget [x] := by simp [fits]; exact positive
  rw [fill, List.nil_append, ite_eq_left first]
  cases tail with
  | nil => rfl
  | cons y ys =>
    have fail : ¬fits size count budget [x,y] := by simp [fits, charge]; omega
    rw [fill, List.singleton_append, ite_eq_right fail]
    rfl

def arguments (xs : List String) := ((xs.map Json.stringBytes).sum + xs.length) + 2

theorem escapedArguments (xs : List String) :
    arguments xs ≤ (xs.map String.utf8ByteSize).sum * 6 + xs.length * 3 + 2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have := (Json.textBounds x).2
    simp only [arguments, List.map_cons, List.sum_cons, List.length_cons, Json.stringBytes] at ih ⊢
    omega

structure DefaultItem (codec : Codec) (s : Session) : Prop where
  label : s.label.utf8ByteSize ≤ Limits.defaults.label
  cwd : s.cwd.utf8ByteSize ≤ Limits.defaults.text
  title : s.title.utf8ByteSize ≤ Limits.defaults.text
  pwd : s.pwd.utf8ByteSize ≤ Limits.defaults.text
  argv : (s.argv.map String.utf8ByteSize).sum ≤ Limits.defaults.controlBody
  arity : s.argv.length ≤ Limits.defaults.controlBody
  remaining : encoded codec s ≤ arguments s.argv + Json.stringBytes s.label + Json.stringBytes s.cwd +
    Json.stringBytes s.title + Json.stringBytes s.pwd + 393216

theorem defaultItem {codec s} (h : DefaultItem codec s) : encoded codec s + 1 ≤ Limits.defaults.maxFrame - 4096 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, rest⟩ := h
  simp only [Limits.defaults] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  unfold Json.stringBytes at rest
  have := (Json.textBounds s.label).2
  have := (Json.textBounds s.cwd).2
  have := (Json.textBounds s.title).2
  have := (Json.textBounds s.pwd).2
  have := escapedArguments s.argv
  omega

theorem defaultPage {codec : Codec} {rows after request cut}
    (env : Envelope (list (encoded codec) Limits.defaults.page (Limits.defaults.maxFrame - 4096) rows after) request cut)
    (items : ∀ s ∈ candidates rows after, DefaultItem codec s) :
    (payload codec (list (encoded codec) Limits.defaults.page (Limits.defaults.maxFrame - 4096) rows after) request cut).utf8ByteSize ≤
      Limits.defaults.maxFrame :=
  frame (bounds _ _ _ rows after) env (fun x _ eq => defaultItem (items x (by simp [eq])))

end V2.Pages

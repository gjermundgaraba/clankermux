import V2.Json
import V2.Size

namespace V2.Payload

inductive Mode where
  | send
  | receive
  deriving DecidableEq

inductive Presence where
  | required
  | optional
  | nullAsAbsent
  deriving DecidableEq

structure Field (α : Type) where
  name : String
  presence : Presence
  type : α

inductive Shape where
  | uint (bits : Nat)
  | text
  | choice (values : List String)
  | record (extensions : Bool) (fields : List (Field Shape))
  | named (name : String) (body : Shape)

def Presence.accepts (p : Presence) (mode : Mode) (check : Json → Bool) : Option Json → Bool
  | none => decide (p ≠ .required)
  | some .null => decide (mode = .receive ∧ p = .nullAsAbsent)
  | some v => check v

def knownKeys (extensions : Bool) (names : List String) (values : List (String × Json)) : Bool :=
  let keys := values.map Prod.fst
  (extensions || keys.all names.contains) &&
    decide ((keys.filter names.contains).Nodup)

def Shape.accepts (mode : Mode) : Shape → Json → Bool
  | .named _ body, v => body.accepts mode v
  | .uint bits, .int i => decide (0 ≤ i ∧ i < 2^bits)
  | .text, .str _ => true
  | .choice values, .str s => values.contains s
  | .choice values, .obj [(s, .null)] => decide (mode = .receive) && values.contains s
  | .record extensions fields, .obj values =>
    knownKeys extensions (fields.map Field.name) values &&
      fields.all fun f =>
        f.presence.accepts mode (f.type.accepts mode) (values.lookup f.name)
  | _, _ => false
termination_by shape _ => sizeOf shape
decreasing_by
  · simp; omega
  · rename_i hf j
    have := List.sizeOf_lt_of_mem hf
    cases f; simp at this ⊢; omega

theorem sentAccepted (shape : Shape) (v : Json) (h : shape.accepts .send v) :
    shape.accepts .receive v := by
  cases shape with
  | named n s =>
    rw [Shape.accepts] at h ⊢
    exact sentAccepted s v h
  | record extensions fs =>
    cases v <;> simp only [Shape.accepts, Bool.false_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h ⊢
    refine ⟨h.1, fun f hf => ?_⟩
    have key := h.2 f hf
    match hval : List.lookup f.name _ with
    | none => rw [hval] at key; exact key
    | some j =>
      rw [hval] at key
      have ih := sentAccepted f.type j
      cases j <;> simp only [Presence.accepts] at key ⊢
      · simp at key
      all_goals exact ih key
  | choice values =>
    cases v <;> try (simp only [Shape.accepts] at h ⊢; assumption)
    rw [Shape.accepts.eq_def] at h
    split at h <;> simp_all
  | _ => cases v <;> simp only [Shape.accepts] at h ⊢ <;> assumption
termination_by sizeOf shape
decreasing_by
  all_goals subst shape
  · have := List.sizeOf_lt_of_mem hf
    cases f; simp at this ⊢; omega
  · simp; omega

theorem closed (fs : List (Field Shape)) (xs : List (String × Json)) (mode : Mode)
    (h : (Shape.record false fs).accepts mode (.obj xs)) :
    ∀ entry ∈ xs, entry.1 ∈ fs.map Field.name := by
  simp [Shape.accepts, knownKeys] at h
  intro p hp
  exact List.mem_map.mpr (h.1.1 _ _ hp)

theorem required {e : Bool} (fs : List (Field Shape)) (xs : List (String × Json)) (mode : Mode)
    (h : (Shape.record e fs).accepts mode (.obj xs)) (name : String) (s : Shape)
    (hf : ⟨name, .required, s⟩ ∈ fs) : (xs.lookup name).isSome := by
  rw [Shape.accepts, Bool.and_eq_true, List.all_eq_true] at h
  have found := h.2 _ hf
  cases hx : xs.lookup name <;> simp [hx, Presence.accepts] at found ⊢

theorem extension (fs : List (Field Shape)) (xs : List (String × Json)) (mode : Mode)
    (k : String) (v : Json) (fresh : k ∉ fs.map Field.name) :
    (Shape.record true fs).accepts mode (.obj ((k,v)::xs)) =
      (Shape.record true fs).accepts mode (.obj xs) := by
  have hn (f : Field Shape) (hf : f ∈ fs) : k ≠ f.name :=
    fun eq => fresh (eq ▸ List.mem_map_of_mem hf)
  simp [Shape.accepts, knownKeys, fresh]
  apply congrArg _
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  apply forall_congr'; intro f; apply forall_congr'
  intro hf
  simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm (hn f hf))]

def scheme := Shape.named "Scheme" (.choice ["light", "dark"])

def profile := Shape.named "Profile" (.record false [
  ⟨"fg", .nullAsAbsent, .text⟩,
  ⟨"bg", .nullAsAbsent, .text⟩,
  ⟨"cursor", .nullAsAbsent, .text⟩,
  ⟨"scheme", .nullAsAbsent, scheme⟩])

def dimensions : List (Field Shape) :=
  [⟨"cols", .required, .uint 16⟩, ⟨"rows", .required, .uint 16⟩]

def viewport := Shape.named "Viewport" (.record false (dimensions ++ [
  ⟨"cell_width", .nullAsAbsent, .uint 32⟩,
  ⟨"cell_height", .nullAsAbsent, .uint 32⟩,
  ⟨"profile", .optional, profile⟩]))

def resized := Shape.named "Resized" (.record true ([
  ⟨"seq", .required, .uint 64⟩, ⟨"offset", .required, .uint 64⟩] ++ dimensions))

def listParams := Shape.named "ListParams" (.record false [⟨"after", .nullAsAbsent, .text⟩])

def listCursor? (input : Json) : Option String :=
  (input.collapse.member? "after").bind Json.string?

theorem cursorAfter (xs : List (String × Json)) (s : String) :
    listCursor? (.obj (xs ++ [("after", .str s)])) = some s := by
  unfold listCursor?
  rw [Json.collapsedMember, Json.lastMember]
  simp [Json.collapse, Json.string?]

def resizedInput : Json → Json
  | .arr [seq, offset, cols, rows] =>
    .obj [("seq", seq), ("offset", offset), ("cols", cols), ("rows", rows)]
  | v => v

private def optional (key : String) (v : Option α) (encode : α → Json) : List (String × Json) :=
  v.toList.map fun x => (key, encode x)

def profileObject (p : Size.Profile) : Json :=
  .obj (optional "fg" p.fg .str ++ optional "bg" p.bg .str ++ optional "cursor" p.cursor .str ++
    optional "scheme" p.scheme fun s => .str (match s with | .light => "light" | .dark => "dark"))

def viewportObject (r : Size.Report) : Json :=
  .obj ([("cols", .int r.dimensions.cols), ("rows", .int r.dimensions.rows)] ++
    optional "cell_width" r.cellWidth (fun n => .int n) ++
    optional "cell_height" r.cellHeight (fun n => .int n) ++
    optional "profile" r.profile profileObject)

theorem profileShape (p : Size.Profile) : profile.accepts .send (profileObject p) := by
  rcases p with ⟨fg, bg, cursor, tint⟩
  cases fg <;> cases bg <;> cases cursor <;> cases tint <;>
    simp [profile, profileObject, optional, Shape.accepts, knownKeys, Presence.accepts, List.lookup]
  all_goals rename_i s; cases s <;> simp [scheme, Shape.accepts]

private theorem profileMember (p : Size.Profile) :
    Presence.optional.accepts .send (profile.accepts .send) (some (profileObject p)) :=
  profileShape p

theorem viewportShape (r : Size.Report)
    (cols : r.dimensions.cols < 2^16) (rows : r.dimensions.rows < 2^16)
    (width : ∀ w ∈ r.cellWidth, w < 2^32)
    (height : ∀ h ∈ r.cellHeight, h < 2^32) :
    viewport.accepts .send (viewportObject r) := by
  rcases r with ⟨⟨c,r⟩, w,h,p⟩
  cases w <;> cases h <;> cases p <;>
    simp [viewport, Shape.accepts, viewportObject, dimensions, optional,
      knownKeys, List.lookup, profileMember] at * <;>
    simp [Presence.accepts, Shape.accepts] <;> omega

end V2.Payload

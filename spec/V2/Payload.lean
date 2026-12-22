import V2.Base64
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
  | receiverDefault
  | nullAsAbsent
  deriving DecidableEq

structure Field (α : Type) where
  name : String
  presence : Presence
  type : α

inductive Rule where
  | range (low : Nat) (high : Option Nat)
  | positiveLength
  | trueOnly
  | tag (value : String)
  | oneOrMore (names : List String)
  | exactlyOne (names : List String)
  | send

def present (v : Json) (name : String) : Bool :=
  match v.member? name with
  | none | some .null => false
  | _ => true

def Rule.holds : Rule → Json → Bool
  | .range lo hi, .int i => decide (lo ≤ i) && hi.all fun n => decide (i ≤ n)
  | .positiveLength, .str s => !s.isEmpty
  | .positiveLength, .arr xs => !xs.isEmpty
  | .trueOnly, .bool b => b
  | .tag t, .str s => s == t
  | .oneOrMore names, v => names.any (present v)
  | .exactlyOne names, v => names.countP (present v) == 1
  | .send, v =>
    ["text", "keys", "data"].countP (present v) == 1 &&
      (!present v "keys" || match v.member? "paste" with
        | none | some (.bool false) => true
        | _ => false)
  | _, _ => false

inductive Shape where
  | any
  | never
  | sint (bits : Nat)
  | boolean
  | base64
  | array (item : Shape)
  | dict (value : Shape)
  | union (first second : String) (left right : Shape)
  | either (left right : Shape)
  | both (left right : Shape)
  | where_ (rule : Rule) (body : Shape)
  | uint (bits : Nat)
  | text
  | choice (values : List String)
  | record (extensions : Bool) (fields : List (Field Shape))
  | named (name : String) (body : Shape)

def Presence.accepts (p : Presence) (mode : Mode) (check : Json → Bool) : Option Json → Bool
  | none => decide (p ≠ .required ∧ (p ≠ .receiverDefault ∨ mode = .receive))
  | some .null => if p = .required then check .null else
      decide (mode = .receive ∧ p = .nullAsAbsent)
  | some v => check v

def knownKeys (extensions : Bool) (names : List String) (values : List (String × Json)) : Bool :=
  let keys := values.map Prod.fst
  (extensions || keys.all names.contains) &&
    decide ((keys.filter names.contains).Nodup)

def Shape.accepts (mode : Mode) : Shape → Json → Bool
  | .named _ body, v => body.accepts mode v
  | .any, _ => true
  | .sint bits, .int i => decide (-(2^(bits - 1)) ≤ i ∧ i < 2^(bits - 1))
  | .boolean, .bool _ => true
  | .array s, .arr xs => xs.all (s.accepts mode)
  | .dict s, .obj xs =>
    decide ((xs.map Prod.fst).Nodup) && xs.all (fun p => s.accepts mode p.2)
  | .union a b l r, v =>
    (decide (mode = .receive) || (v.member? a).isSome != (v.member? b).isSome) &&
      (l.accepts mode v || r.accepts mode v)
  | .either l r, v => l.accepts mode v || r.accepts mode v
  | .both l r, v => l.accepts mode v && r.accepts mode v
  | .where_ rule s, v => rule.holds v && s.accepts mode v
  | .uint bits, .int i => decide (0 ≤ i ∧ i < 2^bits)
  | .base64, .str s => (Base64.decode? s).isSome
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
  all_goals try (simp <;> omega)
  · rename_i hf j
    have := List.sizeOf_lt_of_mem hf
    cases f; simp at this ⊢; omega

theorem sentAccepted (shape : Shape) (v : Json) (h : shape.accepts .send v) :
    shape.accepts .receive v := by
  cases shape with
  | named n s =>
    rw [Shape.accepts] at h ⊢
    exact sentAccepted s v h
  | union a b l r =>
    simp only [Shape.accepts, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨by simp, h.2.imp (sentAccepted l v) (sentAccepted r v)⟩
  | either l r =>
    rw [Shape.accepts, Bool.or_eq_true] at h ⊢
    exact h.imp (sentAccepted l v) (sentAccepted r v)
  | both l r =>
    rw [Shape.accepts, Bool.and_eq_true] at h ⊢
    exact ⟨sentAccepted l v h.1, sentAccepted r v h.2⟩
  | where_ rule s =>
    rw [Shape.accepts, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, sentAccepted s v h.2⟩
  | array s =>
    cases v <;> simp only [Shape.accepts, Bool.false_eq_true, List.all_eq_true] at h ⊢
    exact fun x hx => sentAccepted s x (h x hx)
  | dict s =>
    cases v <;> simp only [Shape.accepts, Bool.false_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h ⊢
    exact ⟨h.1, fun p hp => sentAccepted s p.2 (h.2 p hp)⟩
  | record extensions fs =>
    cases v <;> simp only [Shape.accepts, Bool.false_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h ⊢
    refine ⟨h.1, fun f hf => ?_⟩
    have key := h.2 f hf
    match hval : List.lookup f.name _ with
    | none =>
      rw [hval] at key
      simp [Presence.accepts] at key ⊢
      exact key.1
    | some j =>
      rw [hval] at key
      have ih := sentAccepted f.type j
      cases j <;> simp only [Presence.accepts] at key ⊢
      · split at key <;> simp_all
      all_goals exact ih key
  | choice values =>
    cases v <;> try (simp only [Shape.accepts] at h ⊢; assumption)
    rw [Shape.accepts.eq_def] at h
    split at h <;> simp_all
  | _ => cases v <;> simp only [Shape.accepts] at h ⊢ <;> assumption
termination_by sizeOf shape
decreasing_by
  all_goals subst shape; try (simp <;> omega)
  · have := List.sizeOf_lt_of_mem hf
    cases f; simp at this ⊢; omega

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

def sizeFields := dimensions ++ [
  ⟨"cell_width", .nullAsAbsent, .uint 32⟩,
  ⟨"cell_height", .nullAsAbsent, .uint 32⟩]

def viewport := Shape.named "Viewport" (.record false (sizeFields ++ [
  ⟨"profile", .optional, profile⟩,
  ⟨"intent", .nullAsAbsent, .named "ViewportIntent" (.choice ["follow", "claim"])⟩]))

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

def viewportObject (r : Size.Report) (intent : Option Size.Intent := none) : Json :=
  .obj ([("cols", .int r.dimensions.cols), ("rows", .int r.dimensions.rows)] ++
    optional "cell_width" r.cellWidth (fun n => .int n) ++
    optional "cell_height" r.cellHeight (fun n => .int n) ++
    optional "profile" r.profile profileObject ++
    optional "intent" intent fun i => .str (match i with | .follow => "follow" | .claim => "claim"))

theorem profileShape (p : Size.Profile) : profile.accepts .send (profileObject p) := by
  rcases p with ⟨fg, bg, cursor, tint⟩
  cases fg <;> cases bg <;> cases cursor <;> cases tint <;>
    simp [profile, profileObject, optional, Shape.accepts, knownKeys, Presence.accepts, List.lookup]
  all_goals rename_i s; cases s <;> simp [scheme, Shape.accepts]

private theorem profileMember (p : Size.Profile) :
    Presence.optional.accepts .send (profile.accepts .send) (some (profileObject p)) :=
  profileShape p

theorem viewportShape (r : Size.Report) (intent : Option Size.Intent)
    (cols : r.dimensions.cols < 2^16) (rows : r.dimensions.rows < 2^16)
    (width : ∀ w ∈ r.cellWidth, w < 2^32)
    (height : ∀ h ∈ r.cellHeight, h < 2^32) :
    viewport.accepts .send (viewportObject r intent) := by
  rcases r with ⟨⟨c,r⟩, w,h,p⟩
  rcases intent with _ | _ | _ <;> cases w <;> cases h <;> cases p <;>
    simp [viewport, Shape.accepts, viewportObject, sizeFields, dimensions, optional,
      knownKeys, List.lookup, profileMember] at * <;>
    simp [Presence.accepts, Shape.accepts] <;> omega

end V2.Payload

import V2.Payload

namespace V2.Payload.Fields

def Corresponds (fs : List (Field Shape)) (xs : List (String × Json)) : Prop :=
  (fs.map Field.name).Nodup →
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.fst) ⊆ fs.map Field.name ∧
    ∀ f ∈ fs, f.presence.accepts .send (f.type.accepts .send) (xs.lookup f.name)

theorem fieldsDone : Corresponds [] [] := by simp [Corresponds]

theorem addField {name p ty fs xs} (v : Option Json)
    (ok : Presence.accepts p .send (Shape.accepts .send ty) v) (rest : Corresponds fs xs) :
    Corresponds (⟨name,p,ty⟩ :: fs) (v.toList.map (fun j => (name,j)) ++ xs) := by
  intro distinct
  obtain ⟨newName, others⟩ := List.nodup_cons.mp distinct
  obtain ⟨unique, sub, valid⟩ := rest others
  have fresh : name ∉ xs.map Prod.fst := fun mem => newName (sub mem)
  have absent : xs.lookup name = none := by
    simp only [List.lookup_eq_none_iff, Prod.forall]
    intro a b mem
    rw [bne_iff_ne]
    intro eq
    exact fresh (List.mem_map.mpr ⟨(a,b), mem, eq.symm⟩)
  cases v with
  | none =>
    refine ⟨unique, fun _ mem => List.mem_cons_of_mem _ (sub mem), ?_⟩
    intro f mem
    rcases List.mem_cons.mp mem with rfl | tail
    · simpa [absent] using ok
    · exact valid f tail
  | some value =>
    refine ⟨List.nodup_cons.mpr ⟨fresh, unique⟩, List.cons_subset_cons _ sub, ?_⟩
    intro f mem
    rcases List.mem_cons.mp mem with rfl | tail
    · simpa using ok
    · have neq : f.name ≠ name := fun h => newName (List.mem_map.mpr ⟨f,tail,h⟩)
      simpa [List.lookup, beq_eq_false_iff_ne.mpr neq] using valid f tail

theorem one {name p ty v fs xs}
    (ok : Shape.accepts .send ty v) (present : v ≠ .null) (rest : Corresponds fs xs) :
    Corresponds (⟨name,p,ty⟩ :: fs) ((name,v) :: xs) := by
  apply addField (some v) _ rest
  cases v <;> simp_all [Presence.accepts]

theorem object {fs xs} (nodup : (fs.map Field.name).Nodup) (h : Corresponds fs xs) :
    Shape.accepts .send (.record true fs) (.obj xs) := by
  obtain ⟨keys, _, valid⟩ := h nodup
  simp only [Shape.accepts, knownKeys, Bool.true_or, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  exact ⟨keys.filter _, valid⟩

theorem obj {name fs xs} (nodup : (fs.map Field.name).Nodup) (h : Corresponds fs xs) :
    Shape.accepts .send (.named name (.record true fs)) (.obj xs) := by
  rw [Shape.accepts]
  exact object nodup h

theorem uint {n bits : Nat} (h : n < 2^bits) :
    (Shape.uint bits).accepts .send (.int n) := by
  rw [Shape.accepts, decide_eq_true_eq]
  exact ⟨by simp, by exact_mod_cast h⟩

theorem text (s : String) : Shape.text.accepts .send (.str s) := by rw [Shape.accepts]

theorem boolean (b : Bool) : Shape.boolean.accepts .send (.bool b) := by rw [Shape.accepts]

theorem array {α : Type} {xs : List α} {f : α → Json} {shape : Shape}
    (h : ∀ a ∈ xs, shape.accepts .send (f a)) :
    (Shape.array shape).accepts .send (.arr (xs.map f)) := by
  rw [Shape.accepts, List.all_eq_true]
  simpa using h

theorem variant {name choices v} (h : List.contains choices v) :
    (Shape.named name (.choice choices)).accepts .send (.str v) := by
  rw [Shape.accepts, Shape.accepts]
  exact h

end V2.Payload.Fields

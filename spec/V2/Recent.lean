namespace V2.Recent

structure Item (K V : Type) where
  key : K
  revision : Nat
  value : V
  bytes : Nat
  deriving DecidableEq, Repr

variable {K V : Type}

def weight (xs : List (Item K V)) := (xs.map Item.bytes).sum

def Fits (xs : List (Item K V)) : Prop := xs.length ≤ 8 ∧ weight xs ≤ 8388608

def suffix (room : Nat) : List (Item K V) → List (Item K V)
  | [] => []
  | x :: xs =>
    if xs.length + 1 ≤ 7 ∧ weight (x :: xs) ≤ room then x :: xs else suffix room xs

theorem newest (room : Nat) (xs : List (Item K V)) :
    (suffix room xs).IsSuffix xs ∧ (suffix room xs).length ≤ 7 ∧ weight (suffix room xs) ≤ room := by
  induction xs with
  | nil => simp [suffix, weight]
  | cons x xs ih =>
    rw [suffix]
    split
    · simp_all
    · obtain ⟨front, he⟩ := ih.1
      exact ⟨⟨x :: front, by simp [he]⟩, ih.2⟩

theorem longest (room : Nat) (xs : List (Item K V)) (n : Nat)
    (count : (xs.drop n).length ≤ 7) (bytes : weight (xs.drop n) ≤ room) :
    (xs.drop n).IsSuffix (suffix room xs) := by
  induction xs generalizing n with
  | nil => simp [suffix]
  | cons x xs ih =>
    rw [suffix]
    split
    · exact ⟨_, List.take_append_drop n _⟩
    · rename_i over
      cases n with
      | zero => exact False.elim (over ⟨count, bytes⟩)
      | succ n => exact ih n count bytes

variable [DecidableEq K]

def get (xs : List (Item K V)) (key : K) (rev : Nat) : Option V × List (Item K V) :=
  match xs.findIdx? (fun e => decide (e.key = key)) with
  | none => (none, xs)
  | some i =>
    match xs[i]? with
    | some e => if e.revision = rev then (some e.value, xs) else (none, xs.eraseIdx i)
    | none => (none, xs)

def insert (xs : List (Item K V)) (e : Item K V) : List (Item K V) :=
  if e.bytes > 8388608 then xs
  else suffix (8388608 - e.bytes) (xs.filter (fun x => decide (x.key ≠ e.key))) ++ [e]

theorem bounded {xs : List (Item K V)} (ok : Fits xs) (e : Item K V) : Fits (insert xs e) := by
  unfold insert
  split
  · exact ok
  · obtain ⟨_, count, bytes⟩ := newest (8388608 - e.bytes) (xs.filter (fun x => decide (x.key ≠ e.key)))
    unfold weight at bytes
    simp only [Fits, List.length_append, List.length_cons, List.length_nil, weight, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega

theorem hit (xs : List (Item K V)) (key : K) (rev : Nat) (v : V)
    (seen : (get xs key rev).1 = some v) :
    (get xs key rev).2 = xs ∧ ∃ e ∈ xs, e.key = key ∧ e.revision = rev ∧ e.value = v := by
  unfold get at *
  split at seen
  · contradiction
  · rename_i i found
    obtain ⟨lt, eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    rw [found, List.getElem?_eq_getElem lt] at *
    by_cases same : xs[i].revision = rev
    · simp [same] at seen ⊢
      exact ⟨_, List.getElem_mem lt, of_decide_eq_true eq, same, seen⟩
    · simp [same] at seen

end V2.Recent

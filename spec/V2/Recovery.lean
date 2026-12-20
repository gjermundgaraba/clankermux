module
public import V2.Persist
@[expose] public section
namespace V2.Recovery

abbrev version := Persist.formatVersion

structure Header where
  version : Nat
  engine : String
  session : String
  deriving DecidableEq, Repr

abbrev FileName := List UInt8

def digit (acc : Nat) (b : UInt8) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (10 * acc + (b.toNat - 48)) else none

def generation (n : FileName) : Option Nat :=
  let digits := match n with
    | b :: rest => if b == 43 then rest else n
    | _ => n
  if digits.isEmpty then none else (digits.foldlM digit 0).filter (· < 2^64)

private def decimal (n : Nat) : FileName := n.repr.toByteArray.data.toList

private theorem single (d : Fin 10) : decimal d.val = [UInt8.ofNat (48 + d.val)] := by
  unfold decimal
  rw [Nat.repr_of_lt d.isLt, String.toByteArray_singleton, List.utf8Encode_singleton,
    List.data_toByteArray, List.toList_toArray]
  rw [String.utf8EncodeChar_eq_singleton]
  · rw [← Nat.toNat_digitChar_of_lt_ten d.isLt]
    rfl
  · rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
    change d.val.digitChar.toNat ≤ 127
    rw [Nat.toNat_digitChar_of_lt_ten d.isLt]
    omega

private theorem nextDigit (n d : Nat) (h : d < 10) :
    digit n (UInt8.ofNat (48 + d)) = some (10*n + d) := by
  simp only [digit, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat']
  rw [ite_eq_left (by change 48 ≤ _ ∧ _ ≤ 57; omega)]
  congr 2
  omega

private theorem decimalValue (n : Nat) :
    ∃ b bs, decimal n = b :: bs ∧ b ≠ 43 ∧ (decimal n).foldlM digit 0 = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [single ⟨n,h⟩]
      refine ⟨_, [], rfl, ?_, ?_⟩
      · intro plus
        have eq := congrArg UInt8.toNat plus
        change (48 + n) % 256 = 43 at eq
        omega
      · simpa using nextDigit 0 n h
    · obtain ⟨b, bs, head, first, value⟩ := ih (n / 10) (by omega)
      have step : decimal n = decimal (n / 10) ++ [UInt8.ofNat (48 + n % 10)] := by
        rw [← single ⟨n % 10, by omega⟩]
        unfold decimal
        rw [Nat.repr_eq_repr_append_repr (by omega : 10 ≤ n), String.toByteArray_append,
          ByteArray.data_append, Array.toList_append]
      rw [step]
      refine ⟨b, _, by rw [head, List.cons_append], first, ?_⟩
      rw [List.foldlM_append, value]
      simpa [Nat.div_add_mod] using nextDigit (n / 10) (n % 10) (by omega)

theorem canonical (n : Nat) (bound : n < 2^64) :
    generation (toString n).toUTF8.data.toList = some n := by
  obtain ⟨b, bs, head, first, value⟩ := decimalValue n
  change generation (decimal n) = some n
  rw [head] at value ⊢
  simp [generation, first, value, bound]

def rank (n : FileName) := (generation n).elim 0 Nat.succ

def earlier (a b : FileName) : Bool :=
  decide (rank a < rank b ∨ rank a = rank b ∧ a ≤ b)

inductive Stat where
  | regular | missing | notDirectory | other | failed
  deriving DecidableEq, Repr

def regular : Stat → Option Bool
  | .regular => some true
  | .failed => none
  | _ => some false

structure Files where
  metadata : Stat
  snapshot : Stat
  header : Option Header

def complete (f : Files) : Option Bool := do
  if ← regular f.metadata then regular f.snapshot else some false

def inspect (files : FileName → Files) (n : FileName) : Option Bool :=
  if (generation n).isSome then complete (files n) else some false

inductive Choice where
  | skip | empty | selected (name : FileName)
  deriving DecidableEq, Repr

def choose (files : FileName → Files) : List FileName → Choice
  | [] => .empty
  | n :: ns =>
    match inspect files n with
    | none => .skip
    | some true => .selected n
    | some false => choose files ns

def accepts (engine : String) (session : Option String) (h : Header) : Bool :=
  h.version == version && h.engine == engine && some h.session == session

inductive Outcome where
  | skip | empty | loaded (name : FileName) (header : Header)
  deriving DecidableEq, Repr

def validate (engine : String) (session : Option String) (files : FileName → Files) :
    Choice → Outcome
  | .skip => .skip
  | .empty => .empty
  | .selected n =>
    match (files n).header with
    | none => .skip
    | some h => if accepts engine session h then .loaded n h else .skip

inductive Target where
  | session | child (name : FileName)
  deriving DecidableEq, Repr

structure Startup where
  outcome : Outcome
  attempts : List Target
  warn : Bool
  deriving DecidableEq, Repr

def finish (names : List FileName) (o : Outcome) : Startup :=
  match o with
  | .skip => ⟨o, [], true⟩
  | .empty => ⟨o, [.session], false⟩
  | .loaded n _ => ⟨o, (names.filter (· != n)).map Target.child, false⟩

def recover (engine : String) (session : Option String) (files : FileName → Files)
    (listing : Option (List (Option FileName))) : Startup :=
  match listing.bind (List.mapM id) with
  | none => finish [] .skip
  | some ns =>
    let names := ns.mergeSort earlier
    finish names (validate engine session files (choose files names.reverse))

def demand {α : Type} (read : FileName → Option α) : Outcome → Option α
  | .loaded n _ => read n
  | _ => none

theorem generationBound (n : FileName) (v : Nat) (h : generation n = some v) :
    v < 2^64 := by
  simp [generation, Option.filter_eq_some_iff] at h
  exact h.2.2

theorem completePair (f : Files) :
    complete f = some true ↔ f.metadata = .regular ∧ f.snapshot = .regular := by
  rcases f with ⟨a,b,_⟩
  cases a <;> cases b <;> simp [complete, regular]

theorem neededLookup (f : Files) :
    complete f = none ↔
      f.metadata = .failed ∨ f.metadata = .regular ∧ f.snapshot = .failed := by
  rcases f with ⟨a,b,_⟩
  cases a <;> cases b <;> simp [complete, regular]

theorem ordered (ns : List FileName) :
    (ns.mergeSort earlier).reverse.Pairwise (fun a b => earlier b a = true) := by
  rw [List.pairwise_reverse]
  refine List.pairwise_mergeSort ?_ ?_ ns
  · simp only [earlier, decide_eq_true_eq]
    intro a b c ab bc
    rcases ab with h|⟨h,hab⟩ <;> rcases bc with k|⟨k,hbc⟩
    · exact .inl (Nat.lt_trans h k)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨h.trans k, List.le_trans hab hbc⟩
  · simp only [Bool.or_eq_true, earlier, decide_eq_true_eq]
    intro a b
    rcases Nat.lt_trichotomy (rank a) (rank b) with h|h|h
    · exact .inl (.inl h)
    · rcases List.le_total a b with h'|h'
      · exact .inl (.inr ⟨h,h'⟩)
      · exact .inr (.inr ⟨h.symm,h'⟩)
    · exact .inr (.inl h)

theorem newest (files : FileName → Files) (ns : List FileName) (n : FileName)
    (selected : choose files (ns.mergeSort earlier).reverse = .selected n) :
    n ∈ ns ∧ inspect files n = some true ∧
    ∀ m ∈ ns, inspect files m = some true → earlier m n = true := by
  have perm := (List.reverse_perm (ns.mergeSort earlier)).trans (List.mergeSort_perm ns earlier)
  simp only [← perm.mem_iff]
  clear perm
  have sorted := ordered ns
  generalize (ns.mergeSort earlier).reverse = xs at *
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.pairwise_cons.mp sorted with ⟨first,rest⟩
    simp only [choose] at selected
    cases hx : inspect files x with
    | none => simp [hx] at selected
    | some b =>
      cases b
      · obtain ⟨mem,yes,maximal⟩ := ih (by simpa [hx] using selected) rest
        refine ⟨.tail _ mem, yes, ?_⟩
        intro m hm done
        rcases List.mem_cons.mp hm with rfl|hm
        · simp [hx] at done
        · exact maximal m hm done
      · simp [hx] at selected
        subst x
        refine ⟨.head _, hx, ?_⟩
        intro m hm _
        rcases List.mem_cons.mp hm with rfl|hm
        · simp [earlier]
        · exact first m hm

theorem noCandidate (files : FileName → Files) (xs : List FileName) :
    choose files xs = .empty ↔ ∀ n ∈ xs, inspect files n = some false := by
  induction xs with
  | nil => simp [choose]
  | cons n ns ih =>
    cases h : inspect files n with
    | none => simp [choose, h]
    | some b => cases b <;> simp [choose, h, ih]

theorem lookupFailure (files : FileName → Files) (before after : List FileName)
    (n : FileName) (skipped : ∀ x ∈ before, inspect files x = some false)
    (err : inspect files n = none) : choose files (before ++ n :: after) = .skip := by
  induction before with
  | nil => simp [choose, err]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at skipped
    simp [choose, skipped.1, ih skipped.2]

theorem noFallback (engine : String) (session : Option String) (files : FileName → Files)
    (ns : List FileName) (n : FileName) (sel : choose files ns.reverse = .selected n)
    (bad : ∀ h, (files n).header = some h →
      h.version ≠ version ∨ h.engine ≠ engine ∨ some h.session ≠ session) :
    finish ns (validate engine session files (choose files ns.reverse)) = ⟨.skip, [], true⟩ := by
  rw [sel, validate]
  cases h : (files n).header with
  | none => rfl
  | some hdr =>
    have rejected : accepts engine session hdr = false := by
      rcases bad hdr h with hv|he|hs <;> simp_all [accepts]
    simp [rejected, finish]

theorem pruneOther (ns : List FileName) (n : FileName) (h : Header) (p : Target) :
    p ∈ (finish ns (.loaded n h)).attempts ↔ ∃ m ∈ ns, m ≠ n ∧ p = .child m := by
  cases p <;> simp [finish]

theorem noRetry {α : Type} (read : FileName → Option α)
    (n : FileName) (h : Header) (fail : read n = none) :
    demand read (.loaded n h) = none := fail

structure Directory where
  session : Option String
  listing : Option (List (Option FileName))
  files : FileName → Files

def listed (root : Option (List (Option Directory))) : List Directory :=
  (root.getD []).filterMap id

theorem rootListing (before after : List (Option Directory)) :
    listed (some (before ++ none :: after)) =
      listed (some before) ++ listed (some after) := by
  simp [listed]

theorem listedError (d : Directory) (engine : String)
    (err : d.listing.bind (List.mapM id) = none) :
    recover engine d.session d.files d.listing = ⟨.skip, [], true⟩ := by
  simp [recover, err, finish]

theorem preserved (d : Directory) (engine : String)
    (skip : (recover engine d.session d.files d.listing).outcome = .skip) :
    recover engine d.session d.files d.listing = ⟨.skip, [], true⟩ := by
  unfold recover at *
  split at * <;> simp [finish] at *
  split at skip <;> simp_all

theorem loadedNewest (engine : String) (session : Option String) (files : FileName → Files)
    (ns : List FileName) (n : FileName) (h : Header)
    (ok : validate engine session files (choose files (ns.mergeSort earlier).reverse) = .loaded n h) :
    n ∈ ns ∧ (generation n).isSome ∧ (files n).metadata = .regular ∧ (files n).snapshot = .regular ∧
    (files n).header = some h ∧ h.version = version ∧ h.engine = engine ∧ some h.session = session ∧
    ∀ m ∈ ns, inspect files m = some true → earlier m n = true := by
  cases sel : choose files (ns.mergeSort earlier).reverse with
  | empty | skip => simp [sel, validate] at ok
  | selected name =>
    have prop := newest files ns name sel
    obtain ⟨mem, pair, best⟩ := prop
    have pair : (generation name).isSome ∧ (files name).metadata = .regular ∧
        (files name).snapshot = .regular := by
      unfold inspect at pair
      split at pair
      · exact ⟨by assumption, (completePair _).mp pair⟩
      · contradiction
    simp only [sel, validate] at ok
    split at ok
    · contradiction
    next hdr eq =>
      split at ok
      · next good =>
        cases ok
        simp only [accepts, Bool.and_eq_true, beq_iff_eq] at good
        exact ⟨mem, pair.1, pair.2.1, pair.2.2, eq, good.1.1, good.1.2, good.2, best⟩
      · contradiction


namespace Example

def header : Header := ⟨3, "engine", "s"⟩
def good : Files := ⟨.regular, .regular, some header⟩
def restart (newest : Files) :=
  recover "engine" (some "s") (fun n => if n = [50] then newest else good)
    (some [some [49], some [50]])

theorem aliases :
    generation [255] = none ∧ generation [46,49] = none ∧
    generation [43,49] = some 1 ∧ generation [48,49] = some 1 ∧
    recover "engine" (some "s") (fun _ => good) (some [some [49], some [43,49]]) =
      ⟨.loaded [49] header, [.child [43,49]], false⟩ := by
  simp only [recover, List.mapM_cons, List.mapM_nil, id_eq, Option.bind_some, Option.pure_def, Option.bind_eq_bind, List.mergeSort_pair]
  decide

theorem retry :
    restart {good with snapshot := .failed} = ⟨.skip, [], true⟩ ∧
    restart {good with snapshot := .other} = ⟨.loaded [49] header, [.child [50]], false⟩ ∧
    restart {good with header := none} = ⟨.skip, [], true⟩ ∧
    restart good = ⟨.loaded [50] header, [.child [49]], false⟩ ∧
    demand (fun n => if n = [49] then some true else none) (restart good).outcome =
      none := by
  simp only [restart, recover, List.mapM_cons, List.mapM_nil, id_eq, Option.bind_some, Option.pure_def, Option.bind_eq_bind, List.mergeSort_pair]
  decide

end Example

end V2.Recovery

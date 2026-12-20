import V2.Signals
import V2.PagesSession

namespace V2.ChildClock

structure Civil where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

def lastDay (year month : Nat) : Nat :=
  match month with
  | 2 => if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

def Civil.valid (c : Civil) : Bool :=
  c.year < 10000 && 1 ≤ c.month && c.month ≤ 12 &&
  1 ≤ c.day && c.day ≤ lastDay c.year c.month &&
  c.hour < 24 && c.minute < 60 && c.second < 60

private def two (a b : Char) := (a.toNat - 48) * 10 + (b.toNat - 48)

private def suffix (xs : List Char) : Bool :=
  match xs.reverse with
  | ['Z'] => true
  | 'Z' :: rest =>
    match rest.reverse with
    | '.' :: ds => !ds.isEmpty && ds.all Char.isDigit
    | _ => false
  | _ => false

def parseUTC (s : String) : Option Civil :=
  match s.toList with
  | a :: b :: c :: d :: '-' :: m :: n :: '-' :: i :: j :: 'T' ::
    h :: k :: ':' :: u :: v :: ':' :: p :: q :: rest =>
    let fields := Civil.mk (two a b * 100 + two c d) (two m n)
      (two i j) (two h k) (two u v) (two p q)
    if [a,b,c,d,m,n,i,j,h,k,u,v,p,q].all Char.isDigit && fields.valid && suffix rest then
      some fields
    else none
  | _ => none

private def digit (n : Nat) := Char.ofNat (48 + n % 10)

private def digits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => digits k (n / 10) ++ [digit n]

private def fraction (ns : Nat) : List Char :=
  let xs := ((digits 9 ns).reverse.dropWhile (· == '0')).reverse
  if xs.isEmpty then [] else '.' :: xs

def render (c : Civil) (ns : Fin 1000000000) : String :=
  String.ofList (digits 4 c.year ++ ['-'] ++ digits 2 c.month ++ ['-'] ++
    digits 2 c.day ++ ['T'] ++ digits 2 c.hour ++ [':'] ++ digits 2 c.minute ++
    [':'] ++ digits 2 c.second ++ fraction ns.val ++ ['Z'])

private theorem value (n : Nat) : (digit n).toNat = 48 + n % 10 := by
  unfold digit
  exact (show ∀ k : Fin 10, (Char.ofNat (48 + k.val)).toNat = 48 + k.val by decide) ⟨n % 10, by omega⟩

private theorem decimal (n : Nat) : (digit n).isDigit = true := by
  unfold digit
  exact (show ∀ k : Fin 10, (Char.ofNat (48 + k.val)).isDigit = true by decide) ⟨n % 10, by omega⟩

private theorem pair (n : Nat) (h : n < 100) :
    two (digit (n / 10)) (digit n) = n := by
  simp only [two, value]
  omega

private theorem year (n : Nat) (h : n < 10000) :
    two (digit (n / 10 / 10 / 10)) (digit (n / 10 / 10)) * 100 +
    two (digit (n / 10)) (digit n) = n := by
  simp only [two, value]
  omega

private theorem fractionOK (ns : Nat) : suffix (fraction ns ++ ['Z']) = true := by
  have all : ∀ k n, (digits k n).all Char.isDigit = true := by
    intro k
    induction k with
    | zero => simp [digits]
    | succ k ih => simp [digits, decimal, ih]
  generalize eq : ((digits 9 ns).reverse.dropWhile (· == '0')).reverse = xs
  have valid : xs.all Char.isDigit = true := by
    rw [← eq, List.all_reverse]
    apply List.all_eq_true.mpr
    intro d hd
    exact List.all_eq_true.mp (all 9 ns) d (List.mem_reverse.mp (List.dropWhile_subset _ hd))
  unfold fraction
  rw [eq]
  cases xs <;> simp [suffix, valid] at *

theorem formatted (c : Civil) (ns : Fin 1000000000) (h : c.valid) :
    parseUTC (render c ns) = some c := by
  have bounds := h
  simp [Civil.valid] at bounds
  have days : lastDay c.year c.month ≤ 31 := by
    unfold lastDay
    split <;> first | omega | split <;> omega
  simp only [render, String.toList_ofList, digits, List.nil_append, List.cons_append,
    parseUTC, List.all_cons, List.all_nil, decimal, fractionOK,
    year c.year (by omega), pair c.month (by omega), pair c.day (by omega),
    pair c.hour (by omega), pair c.minute (by omega), pair c.second (by omega)]
  simp [h]

theorem calendar :
    parseUTC "2000-02-29T23:59:59.000000001Z" = some ⟨2000, 2, 29, 23, 59, 59⟩ ∧
    parseUTC "1900-02-29T00:00:00Z" = none ∧
    parseUTC "2025-01-01T00:00:00.Z" = none ∧
    parseUTC "2025-01-01T00:00:00" = none := by decide

structure Fields where
  pid : Option Nat
  status : Status
  createdAt : String
  exitedAt : Option String
  exit : Option Exit
  deriving DecidableEq, Repr

def observe (s : Session) : Fields :=
  ⟨s.pid, s.status, s.createdAt, s.exitedAt, s.exit⟩

inductive Phase where
  | alive (pid : Nat)
  | draining
  | ended (when : String) (status : Exit)

def fields (created : String) : Phase → Fields
  | .alive pid => ⟨some pid, .running, created, none, none⟩
  | .draining => ⟨none, .running, created, none, none⟩
  | .ended t e => ⟨none, .exited, created, some t, some e⟩

theorem beforeEOF (t : String) (phase : Phase) :
    (fields t phase).pid = none ∧ (fields t phase).status = .running ↔
      phase = .draining := by cases phase <;> simp [fields]

def reports (named : Int → String → Prop) : Signals.Reap → Exit → Prop
  | .status none (some code), .code n => n = code
  | .status (some n) none, .signal label => named n label ∧ label ≠ toString n
  | _, _ => False

def listed (p : Signals.Platform) (n : Int) (s : String) : Prop := (s,n) ∈ Signals.names p

theorem code (p : Signals.Platform) (n : Int) :
    reports (listed p) (.status none (some n)) (Signals.result p (.status none (some n))) := rfl

theorem signal (p : Signals.Platform) (n : Int) (label : String) (h : listed p n label) :
    Signals.result p (.status (some n) none) = .signal label ∧
    reports (listed p) (.status (some n) none) (.signal label) := by
  have table : (Signals.names p).all (fun row =>
      Signals.nameOf p row.2 == row.1 && row.1 != toString row.2) = true := by
    cases p <;> decide +kernel
  have eq := List.all_eq_true.mp table (label, n) h
  simp at eq
  exact ⟨congrArg Exit.signal eq.1, h, eq.2⟩

inductive Known (p : Signals.Platform) : Signals.Reap → Prop where
  | code (n : Int) : Known p (.status none (some n))
  | signal (n : Int) (label : String) (h : listed p n label) : Known p (.status (some n) none)

theorem accurate (p : Signals.Platform) (r : Signals.Reap) (known : Known p r) :
    reports (listed p) r (Signals.result p r) := by
  cases known with
  | code n => exact code p n
  | signal n label h =>
    have ⟨eq, ok⟩ := signal p n label h
    rw [eq]
    exact ok

theorem decimals (named : Int → String → Prop) (n : Int) :
    ¬reports named (.status (some n) none) (.signal (toString n)) := by
  simp [reports]

theorem noStatus (named : Int → String → Prop) (e : Exit) :
    ¬reports named .failed e ∧ ¬reports named (.status none none) e := by
  cases e <;> simp [reports]

end V2.ChildClock

module
@[expose] public section

namespace V2.RestoreBudget

structure Sample where
  before : Nat
  after : Nat

def growth (s : Sample) := s.after - s.before

def credit (pages : List Sample) := (pages.map growth).sum

def charged (pages : List Sample) := pages.countP (fun p => growth p > 0)

def wanted (limit ready : Nat) (pages : List Sample) :=
  if credit pages = 0 then limit else max limit (ready + credit pages)

def finite (ceiling limit ready : Nat) (pages : List Sample) :=
  min (ceiling - 1) (wanted limit ready pages)

theorem positive (pages : List Sample) : 0 < charged pages ↔ 0 < credit pages := by
  induction pages with
  | nil => simp [credit, charged]
  | cons s xs ih =>
    simp only [charged, credit, List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq] at *
    split <;> omega

theorem unchanged {ceiling limit ready pages} (fits : limit < ceiling) (empty : credit pages = 0) :
    finite ceiling limit ready pages = limit := by
  simp [finite, wanted, empty]
  omega

theorem least {ceiling limit ready pages} (fits : limit < ceiling) (someGrowth : credit pages > 0)
    (space : ready + credit pages < ceiling) (n : Nat) :
    finite ceiling limit ready pages ≤ n ↔ limit ≤ n ∧ ready + credit pages ≤ n := by
  simp [finite, wanted, Nat.ne_of_gt someGrowth]
  omega

theorem bounded {ceiling limit} (fits : limit < ceiling) (ready : Nat) (pages : List Sample) :
    limit ≤ finite ceiling limit ready pages ∧ finite ceiling limit ready pages < ceiling := by
  unfold finite wanted
  split <;> omega

theorem interleaved (head tail : List Sample) (p : Sample) (shift : Nat) :
    finite ceiling limit ready (head ++ ⟨p.before + shift, p.after + shift⟩ :: tail) =
      finite ceiling limit ready (head ++ p :: tail) := by
  simp [finite, wanted, credit, growth, Nat.add_sub_add_right]

theorem examples :
    finite 20 11 10 [⟨3,5⟩,⟨500,1⟩,⟨1,4⟩] = 15 ∧
    finite 20 1 10 [⟨5,5⟩] = 1 ∧ finite 20 3 8 [⟨1,19⟩] = 19 := by decide

end V2.RestoreBudget

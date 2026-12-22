import V2.KeyScan
import V2.KeyEvent

namespace V2.Client.Activity

abbrev Byte := BitVec 8

inductive State where
  | ready
  | escape (prefix_ : WireBytes)
  | oversized
  | ambiguous (kind : Byte)
  | reply
  | paste (remaining : WireBytes)
  | mouse (units : Nat)
  | continuation (units : Nat)
  deriving DecidableEq, Repr

def pasteEnd : WireBytes := [27,91,50,48,49,126]

def starter (kind b : Byte) : Bool :=
  let digit := 48 ≤ b.toNat && b.toNat ≤ 57
  match kind.toNat with
  | 93 => digit || b.toNat ∈ [76,108]
  | 80 => digit || b.toNat ∈ [33,62]
  | _ => b.toNat = 71

def keyParams (xs : List Nat) :=
  let base := match xs.reverse with
    | event :: 58 :: rest => if event ∈ [49,50] then rest else xs
    | _ => xs
  base.all (fun b => b = 59 || (48 ≤ b && b ≤ 57))

def csi (seq : WireBytes) (body : List Nat) : Bool × State :=
  match body with
  | [77] => (false, .mouse 3)
  | [50,48,48,126] => (true, .paste pasteEnd)
  | [50,48,49,126] => (false, .ready)
  | _ =>
    let pressed := match body.reverse with
      | 117 :: _ => (KeyEvent.key seq).isSome
      | last :: params => last ∈ [65,66,67,68,69,70,72,80,81,83,90,126] && keyParams params.reverse
      | [] => false
    (pressed, .ready)

def complete (seq : WireBytes) : Bool × State :=
  match seq.map BitVec.toNat with
  | [27,kind] =>
    if kind ∈ [93,80,95] then (false, .ambiguous (BitVec.ofNat 8 kind))
    else (kind < 128 && kind ∉ [88,92,94], .ready)
  | [27,79,_] => (true, .ready)
  | 27 :: 91 :: body => csi seq body
  | _ => (false, .ready)

def mouseByte (left : Nat) (b : Byte) : Bool × State :=
  if left = 0 then (true, .ready)
  else if 194 ≤ b.toNat ∧ b.toNat ≤ 223 then (false, .continuation (left - 1))
  else (false, .mouse (left - 1))

def feed (s : State) (b : Byte) : Bool × State :=
  match s with
  | .paste rest =>
    if rest = [b] then (false, .ready)
    else if b.toNat = 27 then (false, .paste pasteEnd.tail)
    else (false, .paste (if rest.head? = some b then rest.tail else pasteEnd))
  | _ =>
    if b.toNat = 27 then (false, .escape [27])
    else match s with
      | .escape prefix_ =>
        let unit := prefix_ ++ [b]
        if KeyScan.scan false unit = .incomplete then
          (false, if unit.length ≥ 64 then .oversized else .escape unit)
        else complete unit
      | .oversized => (false, if 32 ≤ b.toNat ∧ b.toNat ≤ 63 then .oversized else .ready)
      | .ambiguous kind => if starter kind b then (false, .reply) else (true, .ready)
      | .reply =>
        if b.toNat ∈ [10,13] then (true, .ready)
        else (false, if b.toNat ∈ [7,24,26] then .ready else .reply)
      | .mouse n => mouseByte n b
      | .continuation n =>
        if 128 ≤ b.toNat ∧ b.toNat ≤ 191 then (false, .mouse n) else mouseByte n b
      | _ => (true, .ready)

def typed : State → WireBytes → Bool × State
  | s, [] => (false, s)
  | s, b :: bs =>
    let (yes, t) := feed s b
    let (more, last) := typed t bs
    (yes || more, last)

theorem splitAtRead (a b : WireBytes) (s : State) :
    typed s (a ++ b) =
      let x := typed s a
      let y := typed x.2 b
      (x.1 || y.1, y.2) := by
  induction a generalizing s with
  | nil => simp [typed]
  | cons x xs ih => simp [typed, ih, Bool.or_assoc]

def Parameters (xs : WireBytes) := ∀ b ∈ xs, 32 ≤ b.toNat ∧ b.toNat ≤ 63

private theorem scanParams (xs tail : WireBytes) (n : Nat) (valid : Parameters xs) :
    KeyScan.csi n (xs ++ tail) = KeyScan.csi (n + xs.length) tail := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
    have rest : Parameters xs := fun x h => valid x (by simp [h])
    simp [KeyScan.csi,valid b (by simp),ih _ rest,Nat.add_assoc,Nat.add_comm]

theorem params (xs : WireBytes) (valid : Parameters xs) :
    typed .ready ([27,91] ++ xs) =
      (false, if xs.length ≥ 62 then .oversized else .escape ([27,91] ++ xs)) := by
  rw [← List.reverse_reverse xs] at valid ⊢
  generalize xs.reverse = ys at valid ⊢
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons] at valid ⊢
    generalize bs.reverse = ps at ih valid ⊢
    have rest : Parameters ps := fun x h => valid x (by simp [h])
    have range := valid b (by simp)
    have ne : b.toNat ≠ 27 := by omega
    have scan : KeyScan.scan false (([27,91] ++ ps) ++ [b]) = .incomplete := by
      change KeyScan.scan false (27 :: 91 :: (ps ++ [b])) = _
      change KeyScan.csi 2 (ps ++ [b]) = _
      rw [scanParams ps [b] _ rest]
      simp [KeyScan.csi,range]
    rw [← List.append_assoc,splitAtRead,ih rest]
    by_cases big : ps.length ≥ 62
    · rw [ite_eq_left big,ite_eq_left (show (ps ++ [b]).length ≥ 62 by simp;omega)]
      simp [typed,feed,ne,range]
    · simp only [ite_eq_right big,typed,feed,ite_eq_right ne,scan,ite_true]
      simp

theorem ordinary (b : Byte) (plain : b.toNat ≠ 27) :
    typed .ready [b] = (true,.ready) := by
  simp [typed,feed,plain]

private theorem ignored (xs : WireBytes) (valid : Parameters xs) (final : Byte)
    (range : 64 ≤ final.toNat ∧ final.toNat ≤ 126)
    (answer : complete ([27,91] ++ xs ++ [final]) = (false,.ready)) :
    typed .ready (([27,91] ++ xs) ++ [final]) = (false,.ready) := by
  have ne : final.toNat ≠ 27 := by omega
  have stop : ¬final.toNat ≤ 63 := by omega
  rw [splitAtRead,params _ valid]
  by_cases big : xs.length ≥ 62
  · rw [ite_eq_left big]; simp [typed,feed,ne,stop]
  have scanned : KeyScan.scan false (([27,91] ++ xs) ++ [final]) = .sequence (2 + xs.length + 1) := by
    change KeyScan.csi 2 (xs ++ [final]) = _
    rw [scanParams xs [final] _ valid]
    simp [KeyScan.csi,stop,range]
  rw [ite_eq_right big]
  simp only [typed,feed,ite_eq_right ne,scanned,answer]; rfl

theorem cursor (xs : WireBytes) (valid : Parameters xs) :
    typed .ready (([27,91] ++ xs) ++ [82]) = (false,.ready) := by
  apply ignored xs valid 82 (by decide)
  simp [complete]
  unfold csi
  split <;> simp_all
  all_goals rename_i h; have := congrArg List.reverse h; simp at this

theorem functionalRelease (xs : WireBytes) (valid : Parameters xs) (final : Byte)
    (functionKey : final.toNat ∈ [65,66,67,68,69,70,72,80,81,83,90,126]) :
    typed .ready (([27,91] ++ (xs ++ [58,51])) ++ [final]) = (false,.ready) := by
  have legal : Parameters (xs ++ [58,51]) := by
    intro b h
    rcases List.mem_append.mp h with m|m
    · exact valid b m
    simp at m; rcases m with rfl|rfl <;> decide
  simp at functionKey
  have ne : final.toNat ≠ 117 := by omega
  apply ignored _ legal final (by omega)
  simp [complete]
  unfold csi
  split <;> simp_all [keyParams]
  all_goals rename_i h; have := congrArg List.reverse h; simp at this

theorem kittyRelease (xs : WireBytes) (valid : Parameters xs)
    (released : KeyEvent.release ([27,91] ++ xs ++ [117])) :
    typed .ready ([27,91] ++ xs ++ [117]) = (false,.ready) := by
  apply ignored xs valid 117 (by decide)
  have no := KeyEvent.disjoint _ released
  simp [complete]
  unfold csi
  split <;> simp_all
  all_goals rename_i h; have := congrArg List.reverse h; simp at this

theorem reaches :
    typed .ready [] = (false,.ready) ∧
    typed .ready [27] = (false,.escape [27]) ∧
    typed .ready [27,93] = (false,.ambiguous 93) ∧
    typed .ready [27,93,108] = (false,.reply) ∧
    typed .ready [27,91,77] = (false,.mouse 3) ∧
    typed .ready [27,91,77,194] = (false,.continuation 2) ∧
    typed .ready [27,91,50,48,48,126] = (true,.paste pasteEnd) ∧
    typed .ready ([27,91] ++ List.replicate 62 48) = (false,.oversized) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [params]; · simp
  intro b h; simp at h; subst b; decide

theorem restart (s : State) (notPaste : ∀ rest, s ≠ .paste rest) :
    feed s 27 = (false,.escape [27]) := by
  cases s <;> first | rfl | exact False.elim (notPaste _ rfl)

theorem pasteBody (rest : WireBytes) (b : Byte) :
    (feed (.paste rest) b).1 = false := by
  simp [feed]; split; · rfl
  split <;> rfl

def stringBody (xs : WireBytes) := ∀ b ∈ xs, b.toNat ∉ [7,10,13,24,26,27]

theorem response (xs : WireBytes) (body : stringBody xs) :
    typed .reply xs = (false,.reply) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have skip := body b (by simp)
    simp at skip
    have tail : stringBody bs := fun x h => body x (by simp [h])
    simp [typed,feed,skip,ih tail]

theorem strings (kind b : Byte) (valid : kind.toNat ∈ [93,80,95])
    (starts : starter kind b) (xs : WireBytes) (body : stringBody xs) :
    let reply := [27,kind,b] ++ xs
    typed .ready reply = (false,.reply) ∧
    (∀ ender ∈ [[7],[24],[26],[27,92]], typed .ready (reply ++ ender) = (false,.ready)) ∧
    typed .ready (reply ++ [13]) = (true,.ready) ∧
    typed .ready (reply ++ [10]) = (true,.ready) ∧
    typed .ready (reply ++ [27,91,65]) = (true,.ready) := by
  have tag : typed .ready [27,kind] = (false,.ambiguous kind) := by
    simp at valid
    rcases valid with h|h|h
    · rw [show kind = 93 from BitVec.eq_of_toNat_eq h]; rfl
    · rw [show kind = 80 from BitVec.eq_of_toNat_eq h]; rfl
    · rw [show kind = 95 from BitVec.eq_of_toNat_eq h]; rfl
  have fresh : b.toNat ≠ 27 := by
    simp [starter] at starts
    split at starts <;> simp at starts <;> omega
  have began : typed .ready [27,kind,b] = (false,.reply) := by
    rw [show [27,kind,b] = [27,kind] ++ [b] from rfl,splitAtRead,tag]
    simp [typed,feed,fresh,starts]
  dsimp only
  simp only [splitAtRead,began,response xs body]
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  intro ender h
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem focus :
    typed .ready [27,91,73] = (false,.ready) ∧
    typed .ready [27,91,79] = (false,.ready) := ⟨rfl,rfl⟩

theorem ambiguity :
    typed .ready [27,93,108,115] = (false,.reply) ∧
    typed .ready [27,93,49,97,98,99] = (false,.reply) ∧
    typed .ready [27,93,104] = (true,.ready) ∧
    typed .ready [27,91,65] = (true,.ready) ∧
    typed .ready [27,91,66] = (true,.ready) ∧
    typed .ready [27,91,49,59,50,82,120] = (true,.ready) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def pastePrefix : WireBytes → WireBytes → Prop
  | _, [] => True
  | rest, x :: xs => rest ≠ [x] ∧ pastePrefix
      (if x.toNat = 27 then pasteEnd.tail else if rest.head? = some x then rest.tail else pasteEnd) xs

private theorem body (rest xs : WireBytes) (open_ : pastePrefix rest xs)
    (delimiter : rest = pasteEnd ∨ (27 : Byte) ∉ rest) :
    ∃ last, typed (.paste rest) xs = (false,.paste last) ∧ last ≠ [27] := by
  induction xs generalizing rest with
  | nil =>
    refine ⟨rest,rfl,?_⟩
    rintro rfl; simp [pasteEnd] at delimiter
  | cons x xs ih =>
    rw [pastePrefix] at open_
    have tail : (27 : Byte) ∉ rest.tail := by
      rcases delimiter with rfl|h
      · decide
      · exact fun m => h (List.mem_of_mem_tail m)
    obtain ⟨last,h,ne⟩ := ih _ open_.2 (by
      split
      · right; decide
      · split; · exact .inr tail
        · exact .inl rfl)
    refine ⟨last,?_,ne⟩
    by_cases e : x.toNat = 27 <;> simp [e,typed,feed,open_.1] at h ⊢ <;> simp [h]

theorem paste (xs : WireBytes) (open_ : pastePrefix pasteEnd xs) :
    let begin_ := [27,91,50,48,48,126]
    (∃ last, typed .ready (begin_ ++ xs) = (true,.paste last)) ∧
    typed .ready ((begin_ ++ xs) ++ pasteEnd) = (true,.ready) ∧
    (∀ a b, xs ++ pasteEnd = a ++ b → (typed (.paste pasteEnd) a).1 = false) := by
  dsimp only
  obtain ⟨last,h,ne⟩ := body pasteEnd xs open_ (.inl rfl)
  have start : typed .ready [27,91,50,48,48,126] = (true,.paste pasteEnd) := rfl
  have close : typed (.paste last) pasteEnd = (false,.ready) := by
    unfold pasteEnd
    rw [typed]
    simp only [feed,ite_eq_right ne]; rfl
  refine ⟨⟨last,?_⟩,?_,?_⟩
  · rw [splitAtRead,start]; simp [h]
  · rw [splitAtRead,splitAtRead,start]; simp [h,close]
  · intro a b e
    have no : typed (.paste pasteEnd) (a ++ b) = (false,.ready) := by
      rw [← e,splitAtRead,h];simp [close]
    rw [splitAtRead] at no
    simp at no
    exact no.1.1

theorem sgr (xs : WireBytes) (valid : Parameters xs) (final : Byte)
    (mouse : final = 77 ∨ final = 109) :
    typed .ready (([27,91] ++ (60 :: xs)) ++ [final]) = (false,.ready) := by
  have legal : Parameters (60 :: xs) := by
    intro b h
    rcases List.mem_cons.mp h with rfl|m
    · decide
    exact valid b m
  apply ignored _ legal final (by rcases mouse with rfl|rfl <;> decide)
  rcases mouse with rfl|rfl <;> simp [complete,csi]

inductive MouseUnit : WireBytes → Prop where
  | single (b : Byte) (normal : 32 ≤ b.toNat ∧ b.toNat < 128) : MouseUnit [b]
  | double (a b : Byte) (lead : 194 ≤ a.toNat ∧ a.toNat ≤ 223)
      (tail : 128 ≤ b.toNat ∧ b.toNat ≤ 191) : MouseUnit [a,b]

private theorem unit (xs : WireBytes) (n : Nat) (shape : MouseUnit xs) :
    typed (.mouse (n+1)) xs = (false,.mouse n) := by
  cases shape with
  | single b normal =>
    have ne : b.toNat ≠ 27 := by omega
    have notLead : ¬194 ≤ b.toNat := by omega
    simp [typed,feed,mouseByte,ne,notLead]
  | double a b lead tail =>
    have ne : a.toNat ≠ 27 := by omega
    have ne' : b.toNat ≠ 27 := by omega
    simp [typed,feed,mouseByte,ne,ne',lead,tail]

theorem x10 (a b c : WireBytes) (button : MouseUnit a) (x : MouseUnit b) (y : MouseUnit c) :
    typed .ready ([27,91,77] ++ a ++ b ++ c) = (false,.mouse 0) := by
  have start : typed .ready [27,91,77] = (false,.mouse 3) := rfl
  rw [splitAtRead,splitAtRead,splitAtRead,start]
  simp only [unit a 2 button,unit b 1 x,unit c 0 y]; rfl

def batches : State → List WireBytes → List Bool × State
  | s, [] => ([],s)
  | s, x :: xs =>
    let (claim, next) := typed s x
    let (rest, last) := batches next xs
    (claim :: rest,last)

def current (past : List WireBytes) (input : WireBytes) :=
  (typed (batches .ready past).2 input).1

theorem ss3 (last : Byte) :
    batches .ready [[27,79],[last]] =
      if last.toNat = 27 then ([false,false],.escape [27]) else ([false,true],.ready) := by
  by_cases h : last.toNat = 27
  · rw [show last = 27 from BitVec.eq_of_toNat_eq h]; rfl
  rw [ite_eq_right h]
  change (false :: [(feed (.escape [27,79]) last).1 || false], (feed (.escape [27,79]) last).2) = _
  simp [feed,h,KeyScan.scan,KeyScan.escape,complete]

theorem examples :
    batches .ready [[27,79],[77]] = ([false,true],.ready) ∧
    batches .ready [[27,91,50,48],[48,126,120],[121,27,91,50,48],[49,126],[122]] =
      ([false,true,false,false,true],.ready) ∧
    batches .ready [KeyEvent.sequence "97;1:2",KeyEvent.sequence "97;1:3",[27,91,49,59,49,58,51,65]] =
      ([true,false,false],.ready) := by decide

end V2.Client.Activity

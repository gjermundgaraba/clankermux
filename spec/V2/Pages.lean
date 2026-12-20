import V2.PagesSession
import V2.Errors

namespace V2.Pages

inductive Entry where
  | standalone (session : Session)
  | interactive (session : Session)
  | pipe
  deriving DecidableEq

def terminal : Entry → Option Session
  | .pipe => none
  | .standalone s | .interactive s => some s

abbrev Registry := List (String × Entry)

def inspect (rows : Registry) (id : String) :=
  (rows.find? (fun row => row.1 == id)).bind (fun row => terminal row.2)

inductive LabelError where
  | limitExceeded | noSuchSession | internal
  deriving DecidableEq, Repr

def LabelError.code : LabelError → ErrorCode
  | .limitExceeded => .limitExceeded
  | .noSuchSession => .noSuchSession
  | .internal => .internal

def label (rows : Registry) (limit : Nat) (stopping : Bool) (id value : String) :
    Except LabelError Session :=
  if limit < value.utf8ByteSize then .error .limitExceeded
  else match inspect rows id with
  | none => .error .noSuchSession
  | some s =>
    if stopping then .error .internal
    else .ok { s with label := value }

def later (after : Option String) (id : String) :=
  after.all (fun k => decide (k < id))

def candidates (rows : Registry) (after : Option String) : List Session :=
  ((rows.filter fun row => later after row.1).filterMap fun row => terminal row.2).map (·.view false)

def Ascending (xs : List Session) := xs.Pairwise (fun x y => x.id < y.id)

structure Ordered (rows : Registry) : Prop where
  keys : rows.Pairwise (fun x y => x.1 < y.1)
  matchesKey : ∀ row ∈ rows, ∀ s, terminal row.2 = some s → s.id = row.1

theorem membership (rows : Registry) (after : Option String) (s : Session) :
    s ∈ candidates rows after ↔
      ∃ row ∈ rows, later after row.1 ∧ ∃ t, terminal row.2 = some t ∧ t.view false = s := by
  simp [candidates]
  grind

theorem ascending (rows : Registry) (after : Option String) (h : Ordered rows) :
    Ascending (candidates rows after) := by
  induction rows with
  | nil => simp [candidates, Ascending]
  | cons r rows ih =>
    have key := (List.pairwise_cons.mp h.keys)
    have hr := ih ⟨key.2, fun row mem => h.matchesKey row (by simp [mem])⟩
    by_cases test : later after r.1
    · cases eq : terminal r.2 with
      | none => simpa [candidates, test, eq] using hr
      | some s =>
        have cons : candidates (r :: rows) after = s.view false :: candidates rows after := by
          simp [candidates, test, eq]
        rw [cons, Ascending, List.pairwise_cons]
        refine ⟨?_, hr⟩
        intro t mem
        obtain ⟨q, hm, _, v, hit, rfl⟩ := (membership _ _ _).mp mem
        have rel := key.1 q hm
        rw [← h.matchesKey _ (by simp) _ eq, ← h.matchesKey q (by simp [hm]) _ hit] at rel
        exact rel
    · simpa [candidates, test] using hr

structure Page where
  sessions : List Session
  next : Option String
  deriving DecidableEq

def finish (xs : List Session) (more : Bool) : Page :=
  ⟨xs, if more then xs.getLast?.map Session.id else none⟩

variable (size : Session → Nat) (count budget : Nat)

def charge (xs : List Session) := (xs.map (fun s => size s + 1)).sum

def fits (xs : List Session) : Bool :=
  decide (xs.length ≤ count ∧ (xs.length ≤ 1 ∨ charge size xs ≤ budget))

def fill (sent : List Session) : List Session → Page
  | [] => finish sent false
  | x :: xs =>
    if fits size count budget (sent ++ [x]) then fill (sent ++ [x]) xs
    else finish sent true

def list (rows : Registry) (after : Option String) : Page :=
  fill size count budget [] (candidates rows after)

def Best (xs : List Session) (page : Page) : Prop :=
  fits size count budget page.sessions ∧
  ∃ rest, xs = page.sessions ++ rest ∧
    page = finish page.sessions (!rest.isEmpty) ∧
    ∀ x ys, rest = x :: ys → ¬ fits size count budget (page.sessions ++ [x])

theorem longest (xs sent : List Session) (h : fits size count budget sent) :
    Best size count budget (sent ++ xs) (fill size count budget sent xs) := by
  induction xs generalizing sent with
  | nil =>
    rw [fill]
    exact ⟨h, [], rfl, rfl, by simp⟩
  | cons x xs ih =>
    rw [fill]
    split
    next ok => simpa using ih _ ok
    next stop => exact ⟨h, x :: xs, rfl, rfl, by simp [finish, stop]⟩

theorem bounds (rows : Registry) (after : Option String) :
    Best size count budget (candidates rows after) (list size count budget rows after) := by
  exact longest size count budget _ [] (by simp [fits])

theorem progress {xs : List Session} {p : Page} (h : Best size count budget xs p)
    (positive : 0 < count) (nonempty : xs ≠ []) : p.sessions ≠ [] := by
  obtain ⟨_, rest, split, _, stop⟩ := h
  intro emp
  rw [emp, List.nil_append] at split
  subst rest
  cases xs with
  | nil => contradiction
  | cons x xs => exact stop x xs rfl (by simp [emp, fits]; exact positive)

theorem resume {xs : List Session} {p : Page} (h : Best size count budget xs p)
    (order : Ascending xs) (positive : 0 < count) :
    match p.next with
    | none => p.sessions = xs
    | some id =>
      p.sessions.getLast?.map Session.id = some id ∧
      p.sessions ++ xs.filter (fun s => decide (id < s.id)) = xs ∧
      (xs.filter (fun s => decide (id < s.id))).length < xs.length := by
  have advances := progress size count budget h positive
  obtain ⟨_, rest, split, hp, _⟩ := h
  have hn := congrArg Page.next hp
  cases rest with
  | nil => simp [finish] at hn; simp [hn, split]
  | cons y ys =>
    have nonempty := advances (by simp [split])
    let front := p.sessions.dropLast
    let x := p.sessions.getLast nonempty
    have eq : p.sessions = front ++ [x] := (List.dropLast_concat_getLast nonempty).symm
    simp [finish, eq] at hn
    rw [eq, List.append_assoc, List.singleton_append] at split
    rw [split] at order
    obtain ⟨_, tail, cross⟩ := List.pairwise_append.mp order
    have no : front.filter (fun s => decide (x.id < s.id)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t mem
      have ht := cross t mem x (by simp)
      simp; exact fun h => Std.lt_irrefl (Std.lt_trans h ht)
    have yes : (y :: ys).filter (fun s => decide (x.id < s.id)) = y :: ys :=
      List.filter_eq_self.mpr fun _ mem => decide_eq_true (List.pairwise_cons.mp tail |>.1 _ mem)
    have skip : (x :: y :: ys).filter (fun s => decide (x.id < s.id)) = y :: ys := by
      rw [List.filter_cons, yes]
      simp [Std.lt_irrefl]
    simp only [hn, eq, split, List.filter_append, no, skip]
    simp; omega

theorem restrict (rows : Registry) (order : Ordered rows) (after : Option String) (id : String)
    (advance : later after id) :
    (candidates rows after).filter (fun s => decide (id < s.id)) = candidates rows (some id) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have tail := ih ⟨(List.pairwise_cons.mp order.keys).2,
      fun r mem => order.matchesKey r (by simp [mem])⟩
    have incl (h : later (some id) row.1) : later after row.1 := by
      cases after with
      | none => rfl
      | some k => exact decide_eq_true (Std.lt_trans (of_decide_eq_true advance : k < id)
          (of_decide_eq_true h : id < row.1))
    cases hit : terminal row.2 with
    | none =>
      cases first : later after row.1 <;> cases last : later (some id) row.1 <;>
        simpa [candidates, first, last, hit] using tail
    | some t =>
      have key : (t.view false).id = row.1 := order.matchesKey row (by simp) t hit
      have test : decide (id < (t.view false).id) = later (some id) row.1 := by rw [key]; rfl
      by_cases last : later (some id) row.1
      · simpa [candidates, incl last, last, hit, test] using tail
      · cases first : later after row.1 <;> simpa [candidates, first, last, hit, test] using tail

def ids (rows : Registry) := (candidates rows none).map Session.id

theorem remaining (rows : Registry) (order : Ordered rows) (after : Option String) :
    (candidates rows after).map Session.id = (ids rows).filter (later after) := by
  cases after with
  | none => exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | some id =>
    rw [← restrict rows order none id rfl]
    rw [ids, List.filter_map]; rfl

theorem advance (rows nextRows : Registry) (order : Ordered rows) (ordered : Ordered nextRows)
    (same : ids nextRows = ids rows) (after : Option String) (positive : 0 < count)
    (id : String) (next : (list size count budget rows after).next = some id) :
    let page := list size count budget rows after
    let rest := candidates nextRows (some id)
    later after id ∧ page.sessions.getLast?.map Session.id = some id ∧
      page.sessions.map Session.id ++ rest.map Session.id = (candidates rows after).map Session.id ∧
      rest.length < (candidates rows after).length := by
  have best := bounds size count budget rows after
  have resumeStep := resume size count budget best (ascending _ _ order) positive
  rw [next] at resumeStep
  obtain ⟨last, split, smaller⟩ := resumeStep
  have moved : later after id := by
    obtain ⟨s, tail, rfl⟩ := Option.map_eq_some_iff.mp last
    have mem := List.mem_of_getLast? tail
    obtain ⟨r, found, ok, t, view, rfl⟩ := (membership _ _ s).mp (by rw [← split]; simp [mem])
    change later after t.id
    rwa [order.matchesKey r found t view]
  rw [restrict rows order _ _ moved] at split smaller
  have eq : (candidates nextRows (some id)).map Session.id =
      (candidates rows (some id)).map Session.id := by rw [remaining _ ordered, remaining _ order, same]
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  exact ⟨moved, last, by rw [eq, ← List.map_append, split], len ▸ smaller⟩

end V2.Pages

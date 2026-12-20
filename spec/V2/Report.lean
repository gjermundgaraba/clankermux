import V2.Removal

namespace V2.Program

structure Report where
  id : String
  state : Option ProgramState
  kind : Option String
  app : String
  title : String
  message : String
  progress : Option Nat

def field (text : String) := if text.isEmpty then none else some text

def Report.value (p : Report) (now : String) (state : ProgramState) : StatusRecord :=
  ⟨p.id, state, p.kind, field p.app, field p.title, field p.message, p.progress, now,
    if ackable state then some false else none⟩

def existing (t : Table) (id : String) := t.rows.any (·.record.id == id)

def publish (t : Table) (max : Nat) (v : StatusRecord) : List StatusChange × Table :=
  let (victim, next) := evict (store t v) (!existing t v.id) max
  (.changed v .report :: removed victim.toList .evicted, next)

def applyReport (t : Table) (max : Nat) (p : Report) (now : String) :
    List StatusChange × Table :=
  match p.state with
  | none =>
    let (ids, next) := clear t p.id
    (removed ids .clear, next)
  | some state => publish t max (p.value now state)

theorem replacement (t : Table) (max : Nat) (p : Report) (now : String) (state : ProgramState)
    (set : p.state = some state) (old : existing t p.id) :
    applyReport t max p now = ([.changed (p.value now state) .report], store t (p.value now state)) ∧
      (p.value now state).seen = (if ackable state then some false else none) := by
  simp [applyReport, set, publish, evict, Report.value, old, removed]

def Ordered (rows : List Reported) := rows.Pairwise (fun x y => x.record.id < y.record.id)

theorem putOrder (r : Reported) (rows : List Reported) (h : Ordered rows) :
    Ordered (put r rows) ∧ (put r rows).length ≤ rows.length + 1 ∧
    ∀ x ∈ put r rows, x = r ∨ x ∈ rows := by
  induction rows with
  | nil => simp [Ordered, put]
  | cons x xs ih =>
    obtain ⟨least, order⟩ := List.pairwise_cons.mp h
    obtain ⟨sorted, bound, mem⟩ := ih order
    rw [put]
    cases cmp : compare r.record.id x.record.id with
    | lt =>
      have before := Std.compare_eq_lt.mp cmp
      refine ⟨List.pairwise_cons.mpr ⟨?_, h⟩, Nat.le_refl _, by simp⟩
      intro a member
      rcases List.mem_cons.mp member with eq|tail
      · subst a; exact before
      · exact Std.lt_trans before (least a tail)
    | eq =>
      have eq := _root_.Std.LawfulEqOrd.eq_of_compare cmp
      refine ⟨List.pairwise_cons.mpr ⟨?_, order⟩, by simp, ?_⟩
      · simpa [eq] using least
      · intro a member
        rcases List.mem_cons.mp member with same|tail
        · exact .inl same
        · exact .inr (List.mem_cons_of_mem _ tail)
    | gt =>
      refine ⟨List.pairwise_cons.mpr ⟨?_, sorted⟩, by simpa, ?_⟩
      · intro a member
        rcases mem a member with eq|tail
        · subst a
          exact Std.compare_eq_gt.mp cmp
        · exact least a tail
      · intro a member
        rcases List.mem_cons.mp member with same|tail
        · exact .inr (List.mem_cons.mpr (.inl same))
        · exact (mem a tail).imp_right (List.mem_cons_of_mem _)

theorem preservesOrder (t : Table) (max : Nat) (p : Report) (now : String)
    (h : Ordered t.rows) : Ordered (applyReport t max p now).2.rows := by
  cases set : p.state with
  | none =>
    simp only [applyReport, set, clear, discard]
    exact List.Pairwise.filter _ h
  | some state =>
    have order : Ordered (store t (p.value now state)).rows := (putOrder _ _ h).1
    simp only [applyReport, set, publish, evict]
    split
    · split
      · exact order
      · exact List.Pairwise.filter _ order
    · exact order

private theorem replaceSize (v : Reported) (rows : List Reported) (order : Ordered rows)
    (found : rows.any (·.record.id == v.record.id)) : (put v rows).length = rows.length := by
  induction rows with
  | nil => simp at found
  | cons x rows ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    rw [put]
    cases cmp : compare v.record.id x.record.id with
    | eq => rfl
    | gt =>
      have ne := _root_.Std.ne_of_lt (_root_.Std.compare_eq_gt.mp cmp)
      simp [ne] at found
      exact congrArg Nat.succ (ih rest (by simpa using found))
    | lt =>
      have early := _root_.Std.compare_eq_lt.mp cmp
      obtain ⟨r, mem, equal⟩ := List.any_eq_true.mp found
      have last : r.record.id = v.record.id := by simpa using equal
      have smaller : v.record.id < r.record.id := by
        rcases List.mem_cons.mp mem with same|tail
        · subst r; exact early
        · exact _root_.Std.lt_trans early (first r tail)
      exact False.elim ((_root_.Std.ne_of_lt smaller) last.symm)

theorem reportBound (t : Table) (max : Nat) (p : Report) (now : String)
    (order : Ordered t.rows) (fits : t.rows.length ≤ max) :
    (applyReport t max p now).2.rows.length ≤ max := by
  cases state : p.state with
  | none =>
    simp only [applyReport, state, clear, discard]
    exact Nat.le_trans (List.length_filter_le ..) fits
  | some v =>
    let r := p.value now v
    let next := store t r
    simp only [applyReport, state, publish]
    by_cases existingKey : existing t r.id
    · have len : next.rows.length = t.rows.length := replaceSize _ _ order existingKey
      change (match evict next (!existing t r.id) max with
        | (victim, after) => (V2.StatusChange.changed r .report :: removed victim.toList .evicted, after)).2.rows.length ≤ max
      rw [noEviction next max _ (.inl (by simp [existingKey]))]
      exact Nat.le_trans (Nat.le_of_eq len) fits
    · have extra : next.rows.length ≤ max + 1 :=
        Nat.le_trans (putOrder _ _ order).2.1 (Nat.succ_le_succ fits)
      have fresh : (!existing t r.id) = true := by simpa using existingKey
      change (match evict next (!existing t r.id) max with
        | (victim, after) => (V2.StatusChange.changed r .report :: removed victim.toList .evicted, after)).2.rows.length ≤ max
      rw [fresh]
      by_cases ok : next.rows.length ≤ max
      · rw [noEviction next max true (.inr ok)]
        exact ok
      obtain ⟨victim, mem, _, run⟩ := evictionOldest next max (by omega)
      rw [run]
      have shorter : (next.rows.filter (·.record.id != victim.record.id)).length < next.rows.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨victim, mem, by simp⟩
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le shorter extra)

end V2.Program

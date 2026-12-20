import V2.Report
import V2.Attention

namespace V2.Program

structure Clock (t : Table) : Prop where
  unique : (t.rows.map Reported.tick).Nodup
  range : ∀ n ∈ t.rows.map Reported.tick, 0 < n ∧ n ≤ t.tick

private theorem putTicks (x : Reported) (rows : List Reported) :
    let ys := (put x rows).map Reported.tick
    let xs := x.tick :: rows.map Reported.tick
    ys ⊆ xs ∧ (xs.Nodup → ys.Nodup) := by
  induction rows with
  | nil => simp [put]
  | cons r rs ih =>
    rw [put]
    split
    · exact ⟨fun _ h => h, id⟩
    · simp only [List.map_cons]
      have sub := List.Sublist.cons_cons x.tick (List.Sublist.cons r.tick
        (List.Sublist.refl (rs.map Reported.tick)))
      exact ⟨sub.subset, fun h => h.sublist sub⟩
    · simp only [List.map_cons]
      have perm := List.Perm.swap x.tick r.tick (rs.map Reported.tick)
      refine ⟨fun _ h => perm.subset (List.cons_subset_cons _ ih.1 h), ?_⟩
      intro fresh
      obtain ⟨first, tail⟩ := List.nodup_cons.mp (perm.symm.nodup_iff.mp fresh)
      exact List.nodup_cons.mpr ⟨fun h => first (ih.1 h), ih.2 tail⟩

theorem Clock.store {t : Table} (h : Clock t) (r : StatusRecord) : Clock (store t r) := by
  have fresh : t.tick + 1 ∉ t.rows.map Reported.tick := fun present =>
    Nat.not_succ_le_self _ (h.range _ present).2
  have sub := putTicks ⟨r,t.tick + 1⟩ t.rows
  refine ⟨sub.2 (List.nodup_cons.mpr ⟨fresh,h.unique⟩), ?_⟩
  intro n mem
  rcases List.mem_cons.mp (sub.1 mem) with rfl | tail
  · exact ⟨by simp, Nat.le_refl _⟩
  · exact ⟨(h.range _ tail).1, Nat.le_succ_of_le (h.range _ tail).2⟩

theorem loadClock (rs : List StatusRecord) : Clock (load rs).2 := by
  suffices ∀ xs : List StatusRecord, ∀ t : Table, Clock t → Clock (xs.foldl store t) from
    this _ _ ⟨by simp, by simp⟩
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons r rest ih => exact fun _ h => ih _ (h.store r)

theorem Clock.filter {t : Table} (h : Clock t) (keep : Reported → Bool) :
    Clock {t with rows := t.rows.filter keep} := by
  have sub := (List.filter_sublist (p := keep) (l := t.rows)).map Reported.tick
  exact ⟨h.unique.sublist sub, fun n mem => h.range n (sub.subset mem)⟩

theorem Clock.report {t : Table} (h : Clock t) (max : Nat) (p : Report) (now : String) :
    Clock (applyReport t max p now).2 := by
  cases set : p.state with
  | none => simp only [applyReport, set, clear, discard]; exact h.filter _
  | some state =>
    have next := h.store (p.value now state)
    simp only [applyReport, set, publish, evict]
    split
    · split
      · exact next
      · exact next.filter _
    · exact next

theorem Clock.clean {t : Table} (h : Clock t) : Clock (dropTransient t).2 :=
  h.filter _

theorem Clock.acknowledge {t : Table} (h : Clock t) (ids : Option (List String)) :
    Clock { t with rows := (ack ids t.rows).2 } := by
  constructor <;> simp only [show (ack ids t.rows).2.map Reported.tick = t.rows.map Reported.tick from
    congrArg Prod.fst (noFreshReport ids t.rows)]
  · exact h.unique
  · exact h.range

theorem Clock.complete {t : Table} (h : Clock t) :
    (resolved t.rows).map StatusRecord.id = t.rows.map (·.record.id) :=
  inspectOrder _ (fun _ mem => (h.range _ (List.mem_map_of_mem mem)).1)

end V2.Program

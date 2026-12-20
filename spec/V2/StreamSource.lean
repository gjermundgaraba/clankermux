import V2.Stream

namespace V2.StreamSource

inductive Action where
  | output (bytes : List UInt8)
  | resized (cols rows : Nat)
  | exited (status : Exit)
  deriving DecidableEq, Repr

structure State where
  history : History
  exit : Option Exit
  deriving DecidableEq, Repr

def start : State := ⟨⟨[], []⟩, none⟩

def step (s : State) (a : Action) : Option State :=
  match s.exit with
  | some _ => none
  | none => some <| match a with
    | .output chunk => ⟨s.history.write chunk, none⟩
    | .resized cols rows => ⟨s.history.mark (.resized cols rows), none⟩
    | .exited status => ⟨s.history.mark (.exited status), some status⟩

def run (s : State) : List Action → Option State
  | [] => some s
  | a :: rest => (step s a).bind (fun next => run next rest)

theorem run_append (s : State) (a b : List Action) :
    run s (a ++ b) = (run s a).bind (fun mid => run mid b) := by
  induction a generalizing s with
  | nil => rfl
  | cons a rest ih => simp [run, ih, Option.bind_assoc]

theorem sealed (s : State) (before : List Action) (e : Exit) (a : Action) (rest : List Action) :
    run s (before ++ .exited e :: a :: rest) = none := by
  rw [run_append]
  cases run s before with
  | none => rfl
  | some mid => cases mid with | mk h x => cases x <;> rfl

structure Valid (s : State) : Prop where
  numbered : s.history.markers.map Marker.seq = List.range' 1 s.history.markers.length
  ordered : s.history.markers.Pairwise fun m n => m.offset ≤ n.offset
  bounded : ∀ m ∈ s.history.markers, m.offset ≤ s.history.bytes.length
  final : ∀ m ∈ s.history.markers, ∀ e, m.kind = .exited e →
    m.seq = s.history.markers.length ∧ m.offset = s.history.bytes.length ∧ s.exit = some e

theorem initial : Valid start := by
  constructor <;> simp [start]

theorem preserve {s t a} (v : Valid s) (call : step s a = some t) : Valid t := by
  obtain ⟨h, _ | e⟩ := s
  · have no : ∀ m ∈ h.markers, ∀ e, m.kind ≠ .exited e :=
      fun m mem e exit => nomatch (v.final m mem e exit).2.2
    have numbers : h.markers.map Marker.seq = List.range' 1 h.markers.length := v.numbered
    have bounds : ∀ m ∈ h.markers, m.offset ≤ h.bytes.length := v.bounded
    cases a <;> simp only [step, Option.some.injEq] at call <;> subst t
    · refine ⟨numbers, v.ordered, ?_, fun m mem e exit => absurd exit (no m mem e)⟩
      intro m mem
      simp only [History.write, List.length_append]
      exact Nat.le_trans (bounds m mem) (Nat.le_add_right ..)
    all_goals
      constructor
      · simp [History.mark, numbers, List.range'_1_concat, Nat.add_comm 1]
      · simp only [History.mark, List.pairwise_append, List.pairwise_singleton,
          List.forall_mem_singleton, true_and]
        exact ⟨v.ordered, bounds⟩
      · simp only [History.mark, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨bounds, Nat.le_refl _⟩
      · rw [History.mark]
        intro m mem e exit
        rcases List.mem_append.mp mem with old | new
        · exact absurd exit (no m old e)
        · obtain rfl := List.mem_singleton.mp new
          cases exit <;> simp
  · contradiction

theorem valid {s t actions} (v : Valid s) (call : run s actions = some t) : Valid t := by
  induction actions generalizing s with
  | nil => exact Option.some.inj call ▸ v
  | cons a rest ih =>
    obtain ⟨_, first, tail⟩ := Option.bind_eq_some_iff.mp call
    exact ih (preserve v first) tail

theorem exampleSignal :
    run start [.output [255], .resized 80 24, .exited (.signal "TERM")] =
      some ⟨⟨[255], [⟨1, 1, .resized 80 24⟩, ⟨2, 1, .exited (.signal "TERM")⟩]⟩,
        some (.signal "TERM")⟩ ∧
    run start [.exited (.code 7), .output [65]] = none ∧
    run start [.exited (.code 7), .resized 80 24] = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem resizeBatch (h : History) (changes : List (Nat × Nat)) :
    run ⟨h, none⟩ (changes.map fun (cols, rows) => .resized cols rows) =
      some ⟨⟨h.bytes, h.markers ++
        (changes.zipIdx (h.markers.length + 1)).map fun ((cols, rows), seq) =>
          ⟨seq, h.bytes.length, .resized cols rows⟩⟩, none⟩ := by
  induction changes generalizing h with
  | nil => simp [run]
  | cons d changes ih =>
    obtain ⟨cols, rows⟩ := d
    simp only [List.map_cons, run, step, Option.bind_some, ih, History.mark,
      List.zipIdx_cons, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append]

def sent : Action → Option (List UInt8)
  | .output bytes => some bytes
  | _ => none

theorem streamBytes {s t actions} (exec : run s actions = some t) :
    t.history.bytes = s.history.bytes ++ (actions.filterMap sent).flatten := by
  induction actions generalizing s with
  | nil => cases exec; simp
  | cons a rest ih =>
    obtain ⟨mid, wrote, next⟩ := Option.bind_eq_some_iff.mp exec
    rw [ih next]
    rcases s with ⟨h, _|e⟩
    · cases a <;> cases wrote <;> simp [List.filterMap_cons, sent, V2.History.write, V2.History.mark]
    · contradiction

theorem markerBound {s t actions} (exec : run s actions = some t) :
    t.history.markers.length ≤ s.history.markers.length + actions.length := by
  induction actions generalizing s with
  | nil => cases exec; simp
  | cons a rest ih =>
    obtain ⟨mid, wrote, next⟩ := Option.bind_eq_some_iff.mp exec
    apply Nat.le_trans (ih next)
    rcases s with ⟨h, _|e⟩
    · cases a <;> cases wrote <;> simp [V2.History.write, V2.History.mark] <;> omega
    · contradiction

end V2.StreamSource

import V2.Finality

namespace V2

inductive Exit where
  | code (code : Int)
  | signal (signal : String)
  deriving DecidableEq, Repr

structure Cursor where
  offset : Nat
  marker : Nat
  deriving DecidableEq, Repr

inductive MarkerKind where
  | resized (cols rows : Nat)
  | exited (exit : Exit)
  deriving DecidableEq, Repr

structure Marker where
  seq : Nat
  offset : Nat
  kind : MarkerKind
  deriving DecidableEq, Repr

structure History where
  bytes : List UInt8
  markers : List Marker
  deriving DecidableEq, Repr

def History.cursor (h : History) : Cursor := ⟨h.bytes.length, h.markers.length⟩

inductive StreamEvent where
  | output (offset : Nat) (bytes : List UInt8)
  | marker (value : Marker)
  deriving DecidableEq, Repr

def StreamEvent.tag : StreamEvent → StreamFrame
  | .output .. => .output
  | .marker ⟨_, _, .resized ..⟩ => .resized
  | .marker ⟨_, _, .exited ..⟩ => .exited

def History.write (h : History) (chunk : List UInt8) : History :=
  { h with bytes := h.bytes ++ chunk }

def History.mark (h : History) (k : MarkerKind) : History :=
  { h with markers := h.markers ++ [⟨h.markers.length + 1, h.bytes.length, k⟩] }

def History.Genuine (h : History) (c : Cursor) : Prop :=
  c.offset ≤ h.bytes.length ∧ c.marker ≤ h.markers.length ∧
  (∀ m ∈ h.markers.take c.marker, m.offset ≤ c.offset) ∧
  (∀ m ∈ h.markers.drop c.marker, c.offset ≤ m.offset)

theorem History.Genuine.write {h c} (valid : History.Genuine h c) (chunk : List UInt8) :
    (h.write chunk).Genuine c := by
  exact ⟨by simp [History.write]; exact Nat.le_trans valid.1 (Nat.le_add_right ..), valid.2⟩

theorem History.Genuine.mark {h c} (valid : History.Genuine h c) (k : MarkerKind) :
    (h.mark k).Genuine c := by
  obtain ⟨lo, hi, seen, unseen⟩ := valid
  simp only [History.mark, Genuine, List.length_append, List.take_append_of_le_length hi,
    List.drop_append_of_le_length hi, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨lo, Nat.le_trans hi (Nat.le_add_right ..), seen, unseen, lo⟩

def History.minimumTail (h : History) (ring markers : Nat) : Cursor :=
  let first := h.bytes.length - ring
  let before := h.markers.countP fun m => decide (m.offset < first)
  ⟨first, max before (h.markers.length - markers)⟩

def Cursor.covers (offered lost : Cursor) : Bool :=
  lost.offset ≤ offered.offset && lost.marker ≤ offered.marker

inductive Bootstrap where
  | snapshot (cut : Cursor)
  | resume (fromCursor : Cursor)
  deriving DecidableEq, Repr

def History.bootstrap (h : History) (lost : Cursor) (candidate : Option Cursor) : Bootstrap :=
  match candidate with
  | some c =>
    if c.covers lost && c.offset ≤ h.bytes.length && c.marker ≤ h.markers.length then
      .resume c
    else .snapshot h.cursor
  | none => .snapshot h.cursor

def StreamEvent.payload : StreamEvent → List UInt8
  | .output _ bytes => bytes
  | .marker _ => []

def StreamEvent.records : StreamEvent → List Marker
  | .output .. => []
  | .marker value => [value]

def track (limit : Nat) (start : Cursor) : List StreamEvent → Option Cursor
  | [] => some start
  | .output b xs :: rest =>
      if b = start.offset ∧ 0 < xs.length ∧ xs.length + 8 ≤ limit then
        track limit ⟨b + xs.length, start.marker⟩ rest
      else none
  | .marker m :: rest =>
      if m.offset = start.offset ∧ m.seq = start.marker + 1 then
        track limit ⟨start.offset, m.seq⟩ rest
      else none

theorem track_append (limit : Nat) (start : Cursor) (a b : List StreamEvent) :
    track limit start (a ++ b) = (track limit start a).bind (fun mid => track limit mid b) := by
  induction a generalizing start with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp only [List.cons_append, track] <;> split <;> simp [ih]

structure History.Delivers (h : History) (limit : Nat) (start : Cursor)
    (events : List StreamEvent) (finish : Cursor) : Prop where
  origin : h.Genuine start
  aligned : h.Genuine finish
  tracked : track limit start events = some finish
  bytes : h.bytes.drop start.offset = events.flatMap StreamEvent.payload ++ h.bytes.drop finish.offset
  markers : h.markers.drop start.marker = events.flatMap StreamEvent.records ++ h.markers.drop finish.marker

theorem History.Delivers.append {h limit start mid finish a b}
    (first : History.Delivers h limit start a mid) (next : h.Delivers limit mid b finish) :
    h.Delivers limit start (a ++ b) finish := by
  refine ⟨first.origin, next.aligned, by rw [track_append, first.tracked]; exact next.tracked, ?_, ?_⟩
  · rw [first.bytes, next.bytes, List.flatMap_append, List.append_assoc]
  · rw [first.markers, next.markers, List.flatMap_append, List.append_assoc]

theorem History.Delivers.complete {h limit start events}
    (d : History.Delivers h limit start events h.cursor) :
    events.flatMap StreamEvent.payload = h.bytes.drop start.offset ∧
    events.flatMap StreamEvent.records = h.markers.drop start.marker := by
  exact ⟨by simpa [cursor] using d.bytes.symm, by simpa [cursor] using d.markers.symm⟩

structure History.Serves (h : History) (limit budget : Nat) (start : Cursor)
    (events : List StreamEvent) (finish : Cursor) : Prop extends h.Delivers limit start events finish where
  progress : finish.offset = start.offset + min (h.bytes.length - start.offset) budget
  ties : ∀ m ∈ h.markers.drop finish.marker, finish.offset < m.offset

theorem History.Delivers.agree {h x y start a b finish}
    (left : History.Delivers h x start a finish)
    (right : h.Delivers y start b finish) :
    a.flatMap StreamEvent.payload = b.flatMap StreamEvent.payload ∧
    a.flatMap StreamEvent.records = b.flatMap StreamEvent.records :=
  ⟨List.append_cancel_right (left.bytes.symm.trans right.bytes),
    List.append_cancel_right (left.markers.symm.trans right.markers)⟩

private theorem advance {limit start events finish}
    (valid : track limit start events = some finish) :
    finish.offset = start.offset + (events.flatMap StreamEvent.payload).length ∧
    finish.marker = start.marker + (events.flatMap StreamEvent.records).length := by
  induction events generalizing start with
  | nil =>
    simp only [track, Option.some.injEq] at valid
    subst finish
    exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    cases e <;> simp only [track] at valid <;> split at valid <;> try contradiction
    all_goals
      obtain ⟨off, mk⟩ := ih valid
      dsimp only at off mk
      simp only [List.flatMap_cons, StreamEvent.payload, StreamEvent.records, List.length_append,
        List.length_cons, List.length_nil] <;> constructor <;> omega

private theorem trackedMarkers {limit start events finish}
    (valid : track limit start events = some finish) :
    ∀ m ∈ events.flatMap StreamEvent.records, start.offset ≤ m.offset ∧ m.offset ≤ finish.offset := by
  induction events generalizing start with
  | nil => simp
  | cons e rest ih =>
    cases e <;> simp only [track] at valid <;> split at valid <;> try contradiction
    all_goals
      have next := ih valid
      have progress := (advance valid).1
      dsimp only at next progress
      simp only [List.flatMap_cons, StreamEvent.records, List.nil_append, List.cons_append,
        List.forall_mem_cons]
    · intro m hm
      have := next m hm
      omega
    · exact ⟨by constructor <;> omega, next⟩

theorem History.Delivers.interrupt {h limit start a b finish}
    (d : History.Delivers h limit start (a ++ b) finish) :
    ∃ mid, h.Delivers limit start a mid ∧ h.Delivers limit mid b finish := by
  have steps := d.tracked
  rw [track_append] at steps
  cases hs : track limit start a with
  | none => simp [hs] at steps
  | some mid =>
    rw [hs] at steps
    obtain ⟨offset, seq⟩ := advance hs
    have bytes := d.bytes
    have markers := d.markers
    rw [List.flatMap_append, List.append_assoc] at bytes markers
    have rest : h.bytes.drop mid.offset = b.flatMap StreamEvent.payload ++ h.bytes.drop finish.offset := by
      rw [offset, ← List.drop_drop, bytes, List.drop_left]
    have later : h.markers.drop mid.marker = b.flatMap StreamEvent.records ++ h.markers.drop finish.marker := by
      rw [seq, ← List.drop_drop, markers, List.drop_left]
    have middle : h.Genuine mid := by
      obtain ⟨off, count⟩ := advance (events := b) steps
      obtain ⟨hi, bound, _, tail⟩ := d.aligned
      obtain ⟨_, first, seen, _⟩ := d.origin
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have prior : h.markers.take mid.marker =
            h.markers.take start.marker ++ a.flatMap StreamEvent.records := by
          rw [seq, List.take_add, markers, List.take_left]
        rw [prior, List.forall_mem_append]
        exact ⟨fun m hm => Nat.le_trans (seen m hm) (by omega), fun m hm => (trackedMarkers hs m hm).2⟩
      · rw [later, List.forall_mem_append]
        exact ⟨fun m hm => (trackedMarkers (events := b) steps m hm).1,
          fun m hm => Nat.le_trans (by omega) (tail m hm)⟩
    exact ⟨mid, ⟨d.origin, middle, hs, by rw [rest, bytes], by rw [later, markers]⟩,
      middle, d.aligned, steps, rest, later⟩

theorem History.Delivers.write {h limit start finish events}
    (d : History.Delivers h limit start events finish)
    (chunk : List UInt8) :
    (h.write chunk).Delivers limit start events finish := by
  have lo := d.origin.1
  have hi := d.aligned.1
  refine ⟨d.origin.write _, d.aligned.write _, d.tracked, ?_, d.markers⟩
  simp only [History.write, List.drop_append_of_le_length lo, List.drop_append_of_le_length hi,
    d.bytes, List.append_assoc]

theorem History.Delivers.mark {h limit start finish events}
    (d : History.Delivers h limit start events finish)
    (k : MarkerKind) :
    (h.mark k).Delivers limit start events finish := by
  have lo := d.origin.2.1
  have hi := d.aligned.2.1
  refine ⟨d.origin.mark _, d.aligned.mark _, d.tracked, d.bytes, ?_⟩
  simp only [History.mark, List.drop_append_of_le_length lo, List.drop_append_of_le_length hi,
    d.markers, List.append_assoc]

theorem History.Serves.all {h limit budget start finish events}
    (s : History.Serves h limit budget start events finish)
    (bounded : ∀ m ∈ h.markers, m.offset ≤ h.bytes.length)
    (enough : h.bytes.length - start.offset ≤ budget) :
    finish = h.cursor ∧ events.flatMap StreamEvent.payload = h.bytes.drop start.offset ∧
    events.flatMap StreamEvent.records = h.markers.drop start.marker := by
  have pos := s.progress
  have valid := s.aligned
  have hi := valid.1
  have last : h.markers.drop finish.marker = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun m hm => Nat.not_le_of_lt (s.ties m hm)
      (Nat.le_trans (bounded m (List.mem_of_mem_drop hm)) (by omega))
  have equal : finish = h.cursor := by
    have a := valid.2.1
    have count := congrArg List.length last
    rw [List.length_drop, List.length_nil] at count
    cases finish
    unfold History.cursor
    congr 1 <;> dsimp at * <;> omega
  subst finish
  exact ⟨rfl, s.toDelivers.complete⟩

namespace StreamExample

def ended := (History.mk [104, 101, 108, 108, 111] []).mark (.exited (.code 7))

theorem reconnect :
    let retained := ended.minimumTail 5 1
    ended.bootstrap retained none = .snapshot ⟨5, 1⟩ ∧
    ended.bootstrap retained (some ⟨0, 0⟩) = .resume ⟨0, 0⟩ ∧
    ended.bootstrap retained (some ⟨0, 1⟩) = .resume ⟨0, 1⟩ ∧
    ended.Genuine ⟨0, 0⟩ ∧ ¬ ended.Genuine ⟨0, 1⟩ ∧
    ended.bootstrap (ended.minimumTail 5 0) (some ⟨0, 0⟩) = .snapshot ⟨5, 1⟩ := by
  simp [History.bootstrap, History.minimumTail, Cursor.covers, History.cursor, ended,
    History.mark, History.Genuine]

theorem due :
    ended.Serves 1024 65536 ⟨0, 0⟩
      [.output 0 [104,101,108,108,111], .marker ⟨1,5,.exited (.code 7)⟩] ⟨5,1⟩ ∧
    ¬ ended.Serves 1024 65536 ⟨0, 0⟩ [] ⟨0,0⟩ ∧
    ended.Serves 1024 65536 ⟨5,1⟩ [] ⟨5,1⟩ := by
  have endCut : ended.Genuine ⟨5,1⟩ := by simp [History.Genuine, ended, History.mark]
  exact ⟨⟨⟨reconnect.2.2.2.1, endCut, by decide, rfl, rfl⟩, rfl, by simp [ended, History.mark]⟩,
    fun d => by have := d.progress; contradiction,
    ⟨⟨endCut, endCut, rfl, rfl, rfl⟩, rfl, by simp [ended, History.mark]⟩⟩

theorem skipped :
    let h := ((History.mk [65] []).mark (.resized 80 24)).write [66]
    ¬ h.Delivers 1024 ⟨0, 0⟩ [.output 0 [65, 66]] ⟨2, 0⟩ := by
  intro h d
  have := d.aligned.2.2.2 ⟨1, 1, .resized 80 24⟩ (by simp [h, History.mark, History.write])
  contradiction

end StreamExample

end V2

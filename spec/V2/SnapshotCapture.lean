import V2.PagesSession
import V2.Errors
import V2.SnapshotTransfer

namespace V2.SnapshotCapture

structure Cut where
  bytes : List UInt8
  cursor : Cursor
  session : Session
  deriving DecidableEq, Repr

def capture (session : Session) (bytes : List UInt8) : Cut :=
  ⟨bytes, session.cursor, session.view false⟩

abbrev Encodes := Nat → Size.Dimensions → List UInt8 → Prop

structure Coherent (encodes : Encodes) (screen : Nat) (view : Session) (cut : Cut) : Prop where
  image : encodes screen ⟨view.cols, view.rows⟩ cut.bytes
  position : cut.cursor = view.cursor
  metadata : cut.session = view.view false

theorem coherent {encodes : Encodes} {screen : Nat} {view : Session} {bytes}
    (image : encodes screen ⟨view.cols, view.rows⟩ bytes) :
    Coherent encodes screen view (capture view bytes) :=
  ⟨image, rfl, rfl⟩

theorem exactCut {encodes screen view cut} (valid : Coherent encodes screen view cut)
    (h : History) (current : view.cursor = h.cursor)
    (ordered : ∀ m ∈ h.markers, m.offset ≤ h.bytes.length) :
    cut.session.cursor = cut.cursor ∧ h.Genuine cut.cursor ∧
    h.bytes.drop cut.cursor.offset = [] ∧ h.markers.drop cut.cursor.marker = [] := by
  rw [valid.position, valid.metadata]
  change view.cursor = _ ∧ _
  rw [current]
  simp [History.Genuine, History.cursor]
  exact ordered

inductive Problem where
  | trackingExceeded | engineFailure | noLiveSession
  deriving DecidableEq, Repr

def retryNs : Nat := 5 * 1000000000

def failure (elapsedNs : Nat) : Problem → Option ErrorCode
  | .trackingExceeded => if elapsedNs < retryNs then none else some .limitExceeded
  | _ => some .internal

theorem waitsOnly (elapsed : Nat) (fault : Problem) :
    failure elapsed fault = none ↔ fault = .trackingExceeded ∧ elapsed < retryNs := by
  cases fault <;> simp [failure]

structure Attempt where
  elapsed : Nat
  screen : Nat
  view : Session
  result : Except Problem (List UInt8)

inductive Outcome where
  | success (cut : Cut)
  | error (code : ErrorCode)
  | interrupted

inductive Run (encodes : Encodes) (id : String) : Nat → List Attempt → Outcome → Prop where
  | interrupt {since} : Run encodes id since [] .interrupted
  | success {since now screen view bytes} :
    since ≤ now → view.id = id → view.status ≠ .restored → encodes screen ⟨view.cols, view.rows⟩ bytes →
    Run encodes id since [⟨now, screen, view, .ok bytes⟩] (.success (capture view bytes))
  | reject {since now screen view fault code} :
    since ≤ now → view.id = id → failure now fault = some code →
    Run encodes id since [⟨now, screen, view, .error fault⟩] (.error code)
  | wake {since now screen view fault rest out} :
    since ≤ now → view.id = id → failure now fault = none → Run encodes id now rest out →
    Run encodes id since (⟨now, screen, view, .error fault⟩ :: rest) out

theorem lastObservation {encodes id since attempts cut}
    (run : Run encodes id since attempts (.success cut)) :
    ∃ a, attempts.getLast? = some a ∧ since ≤ a.elapsed ∧
      Coherent encodes a.screen a.view cut ∧ cut.session.id = id ∧ cut.session.status ≠ .restored := by
  generalize eq : Outcome.success cut = out at run
  induction run with
  | interrupt | reject => contradiction
  | success time same active image =>
    cases eq
    exact ⟨_, rfl, time, coherent image, same, active⟩
  | wake time _ _ _ ih =>
    obtain ⟨a, last, later, valid⟩ := ih eq
    exact ⟨a, by rw [List.getLast?_cons, last]; rfl, Nat.le_trans time later, valid⟩

theorem timeout {encodes id since attempts}
    (run : Run encodes id since attempts (.error .limitExceeded)) :
    ∃ now screen view, attempts.getLast? =
      some ⟨now, screen, view, .error .trackingExceeded⟩ ∧ retryNs ≤ now := by
  generalize eq : Outcome.error .limitExceeded = out at run
  induction run with
  | interrupt | success => contradiction
  | reject _ _ err =>
    cases eq
    cases ‹Problem› <;> simp [failure] at err
    exact ⟨_, _, _, rfl, err⟩
  | wake _ _ _ _ ih =>
    obtain ⟨now, screen, view, last, bound⟩ := ih eq
    exact ⟨now, screen, view, by rw [List.getLast?_cons, last]; rfl, bound⟩

def park (file : Option (List UInt8)) (stillParked : Option Session) : Outcome :=
  match file, stillParked with
  | some bytes, some view => .success (capture view bytes)
  | _, _ => .error .internal

theorem parkSuccess {file later cut} :
    park file later = .success cut ↔
    file = some cut.bytes ∧ (later.map (·.view false)) = some cut.session ∧
      cut.cursor = cut.session.cursor := by
  cases file <;> cases later <;> cases cut <;> simp [park, capture, and_comm]
  rintro rfl rfl
  exact eq_comm

theorem parkImage {encodes : Encodes} {screen file later cut}
    (read : park file later = .success cut)
    (saved : Session) (bytes : List UInt8) (stable : later = some saved)
    (contents : file = some bytes) (image : encodes screen ⟨saved.cols, saved.rows⟩ bytes) :
    Coherent encodes screen saved cut := by
  rw [contents, stable] at read
  cases read
  exact coherent image

theorem retryExample (s : Session) :
    let before := { s with id := "s", cols := 80, rows := 24, cursor := ⟨1,0⟩, status := .running, exit := none }
    let after := { before with cols := 81, cursor := ⟨2,2⟩, status := .exited, exit := some (.code 7) }
    let bytes := [255, 0, 42]
    Run (fun t d b => t = 2 ∧ d.cols = 81 ∧ b = bytes) "s" 0
      [⟨retryNs - 1, 1, before, .error .trackingExceeded⟩,
       ⟨retryNs, 2, after, .ok bytes⟩]
      (.success ⟨bytes, ⟨2,2⟩, after.view false⟩) ∧
    failure retryNs .trackingExceeded = some .limitExceeded ∧
    failure 0 .engineFailure = some .internal ∧
    park (some bytes) none = .error .internal := by
  exact ⟨.wake (by decide) rfl (by decide)
    (.success (by decide) rfl (by intro eq; cases eq) ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl⟩

def Cut.image (cut : Cut) (ready : Nat) : SnapshotTransfer.Image :=
  ⟨cut.cursor, cut.bytes, ready⟩

theorem Coherent.transfer {encodes screen view cut ready limit frames}
    (h : Coherent encodes screen view cut)
    (sent : SnapshotTransfer.Complete (cut.image ready) limit frames) :
    frames.head? = some (.attached cut.session.cursor cut.bytes.length) ∧
    frames.flatMap SnapshotTransfer.Frame.payload = cut.bytes ∧
    encodes screen ⟨cut.session.cols, cut.session.rows⟩ cut.bytes ∧
    cut.session = view.view false := by
  refine ⟨?_, sent.conserves.1, by rw [h.metadata]; exact h.image, h.metadata⟩
  obtain ⟨front, rest, ⟨_, chunks, _, _, rfl⟩, _, rfl⟩ := sent
  simp [Cut.image, h.metadata, h.position, Session.view]

end V2.SnapshotCapture

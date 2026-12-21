import ExitBatch
import V2.Admission

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication V2.Admission

namespace ExitAdmission

structure Clock where
  time : Nat → Nat
  mono : ∀ i j, i < j → time i < time j

structure Lag where
  crossing : Option Nat
  release : Option Nat

def Lag.token (lag : Lag) (taken : Nat) : Token :=
  let done := lag.crossing.map (taken + 1 + ·)
  ⟨taken, done, done.bind fun pos => lag.release.map (pos + 1 + ·)⟩

private theorem lifetime (lag : Lag) (taken : Nat) : (lag.token taken).Ordered := by
  rcases lag with ⟨_ | n, _ | m⟩ <;> constructor <;> simp [Lag.token] <;> omega

def scope (clock : Clock) (start : Nat) (last : Option Nat) : Token :=
  ⟨clock.time start, last.map clock.time, last.map (fun i => clock.time (i + 1))⟩

theorem blocked (clock : Clock) (start closed cut : Nat) (source : Source)
    (busy : Option Nat) (child : Option Join)
    (accepted : clock.time (start + 1) < closed) (passed : closed ≤ cut) :
    let a : Attempt := ⟨source, scope clock start none, some (clock.time (start + 1)), busy, child⟩
    a.Admitted closed ∧ a.held cut := by
  have first := clock.mono start (start + 1) (by omega)
  simp [Attempt.Admitted, Attempt.held, scope, Token.held, accepted, show clock.time start ≤ cut by omega]

def probe (clock : Clock) (edges : Edges) : Option (Nat × Nat) :=
  edges.items.zipIdx.findSome? fun
    | (.Probe lock, i) => some (lock.val, clock.time (3 + i))
    | _ => none

def attempt (clock : Clock) (lag : Lag) (wake : Bool) (id : String) (busy : Bool)
    (edges : Edges) (events : Pending) : Attempt :=
  let child := edges.items.zipIdx.findSome? fun
    | (.Join lock, i) => match events.items with
      | [.SessionRemoved key] => some (Join.mk key lock.val (lag.token (clock.time (3 + i))))
      | _ => none
    | _ => none
  let last := 3 + edges.items.length
  ⟨if wake then .wake id (clock.time 0) else .request id,
    scope clock 1 (some last), some (clock.time 2),
    if busy then (probe clock edges).map Prod.fst else none, child⟩

private theorem shape (clock : Clock) (lag : Lag) (wake : Bool) (id : String)
    (gate : Option Std.U64) (winner lock : Std.U64) (busy : Bool) :
    let e := retirementEdges gate (some winner) lock busy
    let p := append ExitBatch.empty [.SessionRemoved id]
    let n := gate.toList.length
    let child := Join.mk id lock.val (lag.token (clock.time (10 + n)))
    probe clock e = some (lock.val, clock.time (9 + n)) ∧
      (attempt clock lag wake id busy e p).child = (if busy then some child else none) ∧
      10 + n < 3 + e.items.length := by
  cases gate <;> cases busy <;> exact ⟨rfl, rfl, by simp [retirementEdges]⟩

theorem withdrawal (clock : Clock) (lag : Lag) (wake : Bool) (id : String)
    (gate : Option Std.U64) (winner lock : Std.U64) (busy : Bool) (closed : Nat)
    {edges : Edges} {events : Pending}
    (observed : ExitBatch.empty.withdraw id gate (some winner) lock busy = ok (edges, events))
    (accepted : clock.time 2 < closed) :
    let a := attempt clock lag wake id busy edges events
    a.Ordered closed ∧ a.Admitted closed ∧
      ∃ pos, probe clock edges = some (lock.val, pos) ∧ pos < clock.time (3 + edges.items.length) ∧
        (busy → a.busy = some lock.val ∧ ∀ j ∈ a.child, pos < j.token.taken) := by
  rw [withdraw] at observed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective observed)
  intro a
  obtain ⟨read, spawned, room⟩ := shape clock lag wake id gate winner lock busy
  let n := gate.toList.length
  let last := 3 + (retirementEdges gate (some winner) lock busy).items.length
  have start := clock.mono 1 2 (by decide)
  have check := clock.mono 2 (10 + n) (by omega)
  have cross := clock.mono (9 + n) (10 + n) (by omega)
  have before := clock.mono (10 + n) last room
  have finish := clock.mono last (last + 1) (by omega)
  have source : a.source.target = some id := by cases wake <;> rfl
  have admitted : a.Admitted closed := ⟨_, rfl, accepted⟩
  have mark : a.busy = (if busy then some lock.val else none) := by
    simp only [a, attempt, read, Option.map_some]
  have join : a.child = (if busy then some ⟨id, lock.val, lag.token (clock.time (10 + n))⟩ else none) :=
    spawned
  refine ⟨?_, admitted, _, read, Nat.lt_trans cross before, ?_⟩
  · constructor
    · cases wake <;> simp [a, attempt]
      exact Nat.le_of_lt (clock.mono 0 1 (by decide))
    · exact ⟨by change ∀ f ∈ some (clock.time last), clock.time 1 ≤ f; simp; omega,
        by change ∀ d ∈ some (clock.time (last + 1)), ∃ f ∈ some (clock.time last), f < d
           simpa using finish⟩
    · intro c hc
      cases (show some (clock.time 2) = some c from hc)
      exact start
    · intro f hf
      cases (show some (clock.time last) = some f from hf)
      exact ⟨_, rfl, by omega⟩
    · exact fun _ _ => ⟨admitted, by simp [source]⟩
    · cases busy <;> simp [join, mark, source]
      exact ⟨⟨_, rfl, check⟩, lifetime lag _⟩
    · intro k hk f hf
      cases (show some (clock.time last) = some f from hf)
      cases busy <;> simp [mark, join] at hk ⊢
      exact before
  · intro h
    simp [mark, join, h, Lag.token, cross, n]

theorem completion (clock : Clock) (lag : Lag) (wake : Bool) (id : String)
    (gate : Option Std.U64) (winner lock : Std.U64) (busy : Bool) (closed cut : Nat)
    {edges : Edges} {events : Pending}
    (observed : ExitBatch.empty.withdraw id gate (some winner) lock busy = ok (edges, events))
    (accepted : clock.time 2 < closed) (passed : closed ≤ cut)
    (empty : (attempt clock lag wake id busy edges events).held cut = false) :
    ∃ pos, probe clock edges = some (lock.val, pos) ∧ pos ≤ cut ∧
      (busy → ∃ j ∈ (attempt clock lag wake id busy edges events).child,
        j.id = id ∧ j.lock = lock.val ∧ pos < j.token.taken ∧
        ∃ cross ∈ j.token.done, pos < cross ∧ cross ≤ cut) := by
  let a := attempt clock lag wake id busy edges events
  obtain ⟨ordered, admitted, pos, read, before, join⟩ :=
    withdrawal clock lag wake id gate winner lock busy closed observed accepted
  obtain ⟨⟨f, hf, le⟩, done⟩ := drained a closed cut ordered passed empty admitted
  cases (show some (clock.time (3 + edges.items.length)) = some f from hf)
  refine ⟨pos, read, by omega, ?_⟩
  intro contended
  obtain ⟨busyLock, time⟩ := join contended
  obtain ⟨j, hj, target, same, cross, hc, earlier⟩ := done lock.val busyLock
  have key : a.source.target = some id := by cases wake <;> rfl
  have first := time j hj
  have start := (ordered.spawn j hj).2.2.2.work cross hc
  exact ⟨j, hj, Option.some.inj (target.symm.trans key), same, first, cross, hc, by omega, earlier⟩

def first (clock : Clock) (closed : Nat) (id : String) (edges : Edges) : Option Attempt :=
  edges.items.zipIdx.findSome? fun
    | (.Automatic, i) =>
      let check := clock.time (i + 1)
      let last := if check < closed then i + 3 else i + 1
      some ⟨.automatic id, scope clock i (some last), some check, none, none⟩
    | _ => none

theorem automatic (clock : Clock) (b : ExitBatch.Batch) (closed screen batch : Nat)
    (status : proto.message.Exit) (result : b.last.exit = some status)
    {id remove installed edges events}
    (observed : ExitBatch.empty.critical b.key b.drain b.last =
      ok ((id, remove, installed, edges), events)) :
    id = b.last.id ∧ remove = ExitBatch.automatic b ∧
    edges.items[7]? = some .Publish ∧ edges.items[8]? = some (.Release b.key) ∧
    (remove = false → first clock closed id edges = none) ∧
    (remove → ∃ a ∈ first clock closed id edges, a.Ordered closed ∧
      clock.time 7 < clock.time 8 ∧ clock.time 8 < a.parent.taken ∧ (a.Admitted closed ↔ clock.time 10 < closed) ∧
      ∃ value ∈ b.last.exit.map StreamProof.exit,
        let calls := V2.Lifecycle.endPlan screen batch id (Pages.project b.last).onExit
          (decide (closed ≤ clock.time 10)) value
        (¬a.Admitted closed → calls = [.pending batch, .exited id value]) ∧
        (a.Admitted closed →
          calls = [.pending batch, .exited id value, .erase id, .defer id] ∧
          ∀ cut, closed ≤ cut → a.held cut = false → clock.time 11 < clock.time 12 ∧ clock.time 12 ≤ cut)) := by
  rw [critical] at observed
  have eq := ok_injective observed
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := eq
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro keep
    rw [keep]
    rfl
  intro remove
  rw [remove]
  let last := if clock.time 10 < closed then 12 else 10
  let a : Attempt := ⟨.automatic b.last.id, scope clock 9 (some last), some (clock.time 10), none, none⟩
  have ordered : a.Ordered closed := by
    have start := clock.mono 9 10 (by decide)
    have work := clock.mono 9 last (by unfold last; split <;> decide)
    have finish := clock.mono last (last + 1) (by omega)
    have checked : clock.time 10 ≤ clock.time last := by
      unfold last
      split
      · exact Nat.le_of_lt (clock.mono 10 12 (by decide))
      · exact Nat.le_refl _
    constructor
    · simp [a]
    · constructor <;> simp [a, scope, Nat.le_of_lt work, finish]
    · simp [a, scope, start]
    · simp [a, scope, checked]
    · simp [a]
    · simp [a]
    · simp [a]
  have published := clock.mono 7 9 (by decide)
  have gate := (precheck a closed (clock.time 10) ordered rfl).2
  have policy : (Pages.project b.last).onExit = .remove := of_decide_eq_true remove
  obtain ⟨_, _, _, yes, no⟩ := V2.Admission.automatic a closed (clock.time 10) ordered rfl
    b.last.id rfl _ published screen batch (StreamProof.exit status)
  refine ⟨a, rfl, ordered, clock.mono 7 8 (by decide), clock.mono 8 9 (by decide), gate,
    StreamProof.exit status, by simp [result], ?_⟩
  rw [policy]
  refine ⟨no, fun admitted => ⟨yes admitted, ?_⟩⟩
  intro cut passed empty
  obtain ⟨f, hf, le⟩ := (drained a closed cut ordered passed empty admitted).1
  simp [a, scope, last, gate.mp admitted] at hf
  exact ⟨clock.mono 11 12 (by decide), hf ▸ le⟩

theorem busyWake :
    let clock : Clock := ⟨id, fun _ _ h => h⟩
    let gate := some (5#u64)
    let screen := some (9#u64)
    let lock := 42#u64
    ∃ edges events, ExitBatch.empty.withdraw "a" gate screen lock true = ok (edges, events) ∧
      let a := attempt clock ⟨some 4, some 1⟩ true "a" true edges events
      a.Ordered 4 ∧ a.Admitted 4 ∧ probe clock edges = some (42, 10) ∧
        a.parent.held 11 ∧ !a.parent.held 15 ∧ a.held 15 ∧ a.held 17 ∧
        a.held 18 = false ∧ a.Settled 18 := by
  intro clock gate screen lock
  have call := withdraw ExitBatch.empty "a" gate screen lock true
  obtain ⟨ordered, admitted, _⟩ :=
    withdrawal clock ⟨some 4, some 1⟩ true "a" gate (9#u64) lock true 4 call (by decide)
  exact ⟨_, _, call, ordered, admitted, rfl, rfl, rfl, rfl, rfl, rfl,
    drained _ _ _ ordered (by decide) rfl admitted⟩

end ExitAdmission

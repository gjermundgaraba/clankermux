import V2.Instances

namespace V2.FirstBad

def observe (p : Phase) : Observation → Option Phase
  | .opened _ => some initial
  | o => match project o with
    | none => some p
    | some frame => step p frame

def slot (e : Event) : Key := (e.connection, e.channel)

def replaceAt (phases : Key → Phase) (key : Key) (next : Phase) :=
  fun k => if k = key then next else phases k

private theorem next (phases : Key → Phase) (start : Nat) (e : Event) (events : List Event) :
    check phases start (e :: events) =
      match observe (phases (slot e)) e.observation with
      | none => some start
      | some next => check (replaceAt phases (slot e) next) (start + 1) events := by
  rcases e with ⟨o, c, ch⟩
  have stream : Std.Stream.next? (Std.toStream (start...*)) =
      some (start, Std.toStream ((start + 1)...*)) := rfl
  have restored : replaceAt phases (c, ch) (phases (c, ch)) = phases := by
    funext k
    simp [replaceAt]
    intro h
    rw [h]
  cases o <;> simp [check, Id.run, stream, observe, project, slot, restored]
  all_goals first | rfl | (cases h : phases (c, ch) <;> simp [step] <;> rfl)

def perSlot (k : Key) (phase : Phase) : List Event → Option Phase
  | [] => some phase
  | e :: es =>
    if k = slot e then (observe phase e.observation).bind (fun q => perSlot k q es)
    else perSlot k phase es

def Good (phases : Key → Phase) (events : List Event) : Prop :=
  ∀ k, (perSlot k (phases k) events).isSome = true

private theorem cons (phases : Key → Phase) (e : Event) (events : List Event) :
    Good phases (e :: events) ↔
      ∃ p, observe (phases (slot e)) e.observation = some p ∧
        Good (replaceAt phases (slot e) p) events := by
  cases h : observe (phases (slot e)) e.observation with
  | none =>
    have bad : ¬Good phases (e :: events) := by
      intro ok
      have here := ok (slot e)
      simp [perSlot, h] at here
    simp [bad]
  | some next =>
    simp only [Option.some.injEq, exists_eq_left']
    apply forall_congr'
    intro k
    by_cases hit : k = slot e
    · subst k
      simp [perSlot, h, replaceAt]
    · simp [perSlot, hit, replaceAt]

private theorem through (n start : Nat) (phases : Key → Phase) (events : List Event) :
    (check phases start events).all (n ≤ ·) ↔ Good phases (events.take (n - start)) := by
  induction events generalizing start phases with
  | nil => simp [check, Good, perSlot]
  | cons e es ih =>
    rw [next]
    by_cases before : start < n
    · rw [show n - start = (n - (start + 1)) + 1 by omega, List.take_succ_cons, cons]
      cases observe (phases (slot e)) e.observation <;> simp [ih, Nat.not_le.mpr before]
    · have first : n ≤ start := Nat.le_of_not_lt before
      have later : n ≤ start + 1 := by omega
      cases observe (phases (slot e)) e.observation <;>
        simp [ih, first, Nat.sub_eq_zero_of_le first, Nat.sub_eq_zero_of_le later, Good, perSlot]

theorem untilIndex (batches : List (List Event)) (n : Nat) :
    (firstBad batches).all (n ≤ ·) ↔ Good (fun _ => initial) (batches.flatten.take n) := by
  simpa [firstBad] using through n 0 (fun _ => initial) batches.flatten

theorem atIndex (batches : List (List Event)) (i : Nat) :
    firstBad batches = some i ↔
      Good (fun _ => initial) (batches.flatten.take i) ∧
      ¬Good (fun _ => initial) (batches.flatten.take (i + 1)) := by
  rw [← untilIndex, ← untilIndex]
  cases firstBad batches <;> simp
  omega

theorem accepted (batches : List (List Event)) :
    firstBad batches = none ↔ Good (fun _ => initial) batches.flatten := by
  cases h : firstBad batches with
  | none =>
    have done := (untilIndex batches batches.flatten.length).mp (by simp [h])
    rw [List.take_length] at done
    simp [done]
  | some n =>
    simp only [reduceCtorEq, false_iff]
    intro good
    have bound := (untilIndex batches (max batches.flatten.length (n + 1))).mpr
      (by rwa [List.take_of_length_le (Nat.le_max_left _ _)])
    simp [h] at bound
    omega

open Channels Instances

def key (i : Instance) : Key := (i.epoch.connection, i.channel.toNat)

def label (server : Nat) (x : Event × Nat) : Option Instances.Observation :=
  (action x.1.observation x.2).map fun a =>
    ⟨⟨server, x.1.connection⟩, BitVec.ofNat 32 x.1.channel, a⟩

private theorem single (i : Instance) (s : State) (x : Event × Nat)
    (fit : x.1.channel < 2 ^ 32) :
    (scan i s ([x].filterMap (label i.epoch.server))).map Prod.snd =
      perSlot (key i) s.2 [x.1] := by
  rcases i with ⟨⟨server, conn⟩, ch, n⟩
  rcases x with ⟨⟨o, c, k⟩, j⟩
  change k < 2 ^ 32 at fit
  have channel : BitVec.ofNat 32 k = ch ↔ ch.toNat = k := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, eq_comm]
  cases o <;>
    simp [label, List.filterMap_cons, scan, atSlot, action, kind, key, slot, channel, perSlot, observe, project,
      show c = conn ↔ conn = c from eq_comm]
  all_goals by_cases here : conn = c ∧ ch.toNat = k <;> simp [here, update]
  all_goals cases s.2 <;> rfl

theorem same (i : Instance) (s : State) (xs : List (Event × Nat))
    (fit : ∀ x ∈ xs, x.1.channel < 2 ^ 32) :
    (scan i s (xs.filterMap (label i.epoch.server))).map Prod.snd =
      perSlot (key i) s.2 (xs.map Prod.fst) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp fit
    have step := single i s x one
    have cont :
        perSlot (key i) s.2 ((x :: xs).map Prod.fst) =
          (perSlot (key i) s.2 [x.1]).bind fun q => perSlot (key i) q (xs.map Prod.fst) := by
      by_cases hit : key i = slot x.1 <;> simp [perSlot, hit]
    rw [cont, ← step]
    rw [show x :: xs = [x] ++ xs from rfl, List.filterMap_append, Instances.append]
    cases scan i s ([x].filterMap (label i.epoch.server)) with
    | none => rfl
    | some state => exact ih state more

def Valid (server : Nat) (xs : List (Event × Nat)) : Prop :=
  ∀ i : Instance, i.epoch.server = server →
    (scan i (i.issuance, initial) (xs.filterMap (label server))).isSome = true

theorem valid (server : Nat) (xs : List (Event × Nat))
    (fit : ∀ x ∈ xs, x.1.channel < 2 ^ 32) :
    Good (fun _ => initial) (xs.map Prod.fst) ↔ Valid server xs := by
  constructor
  · intro good i fixed
    rw [← fixed, ← Option.isSome_map (f := Prod.snd), same i _ xs fit]
    exact good (key i)
  · intro all k
    by_cases small : k.2 < 2 ^ 32
    · let i : Instance := ⟨⟨server, k.1⟩, BitVec.ofNat 32 k.2, 0⟩
      have saved := all i rfl
      change (scan i (i.issuance, initial) (xs.filterMap (label i.epoch.server))).isSome = true at saved
      rw [← Option.isSome_map (f := Prod.snd), same i _ xs fit] at saved
      simpa [key, i, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using saved
    · have absent : ∀ x ∈ xs, k ≠ slot x.1 := by
        intro x mem eq
        exact small (eq ▸ fit x mem)
      clear all fit
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨away, rest⟩ := List.forall_mem_cons.mp absent
        simpa [perSlot, away] using ih rest

theorem allSlots (server : Nat) (batches : List (List (Event × Nat)))
    (fit : ∀ x ∈ batches.flatten, x.1.channel < 2 ^ 32) :
    firstBad (batches.map (List.map Prod.fst)) = none ↔ Valid server batches.flatten := by
  rw [accepted, ← List.map_flatten, valid server _ fit]

theorem first (server : Nat) (batches : List (List (Event × Nat)))
    (fit : ∀ x ∈ batches.flatten, x.1.channel < 2 ^ 32) (i : Nat) :
    firstBad (batches.map (List.map Prod.fst)) = some i ↔
      Valid server (batches.flatten.take i) ∧ ¬Valid server (batches.flatten.take (i + 1)) := by
  have bound (j : Nat) : ∀ x ∈ batches.flatten.take j, x.1.channel < 2 ^ 32 :=
    fun x h => fit x (List.mem_of_mem_take h)
  rw [atIndex, ← List.map_flatten, ← List.map_take, ← List.map_take,
    valid server _ (bound i), valid server _ (bound (i + 1))]

end V2.FirstBad

import SummaryQueue
import OrderActions

open Aeneas Aeneas.Std Result entry.journal
open ExitChoice (Action Choice Selected)

namespace SummaryQueue

def Op.rows (id : String) : Op → List V2.Summary.Observation
  | .published cut _ e => V2.Summary.observe id (cut id) (.event (V2.Refresh.change ⟨0, Publication.project e⟩))
  | .suppressed .. => []
  | .page cut p => ((p.sessions.val.map Pages.project).filter (·.id == id)).map (⟨cut id, true, ·⟩)

def Op.sound : Op → Prop
  | .published _ m e => V2.Publication.allow (Publication.visible m) (Publication.project e) = true
  | _ => True

def pageActions (id : String) (cut : Nat) (p : entry.proto.message.Page) : List Action :=
  (p.sessions.val.filter (fun s => (Pages.project s).id == id)).map fun s => .page ⟨cut, cut, true⟩ s

inductive Pairs (id : String) : List Op → List Action → Prop
  | nil : Pairs id [] []
  | summary {ops xs m cut} (rest : Pairs id ops xs) (c : Choice) (map : c.map = m)
      (at_ : c.source.cut = cut id) :
      Pairs id (.published cut m (c.kind.event c.sent) :: ops) (.summary c :: xs)
  | event {ops xs} (rest : Pairs id ops xs) (cut : Cut) (m e) :
      Pairs id (.published cut m e :: ops) (.event m e :: xs)
  | suppressed {ops xs} (rest : Pairs id ops xs) (m e) :
      Pairs id (.suppressed m e :: ops) (.event m e :: xs)
  | page {ops xs} (rest : Pairs id ops xs) (cut : Cut) (p) :
      Pairs id (.page cut p :: ops) (pageActions id (cut id) p ++ xs)

theorem pageRows (id : String) (cut : Cut) (p : entry.proto.message.Page) :
    ExitChoice.rows (pageActions id (cut id) p) = (Op.page cut p).rows id := by
  simp only [ExitChoice.rows, pageActions, Op.rows]
  induction p.sessions.val with
  | nil => rfl
  | cons s xs ih =>
    by_cases h : (Pages.project s).id = id <;> simp_all [Action.row]

theorem quiet {id : String} {m e} {cut : Cut} (other : ExitChoice.Other id m e)
    (sound : (Op.published cut m e).sound) : (Op.published cut m e).rows id = [] := by
  cases e with
  | SessionCreated s =>
    simpa [Op.rows, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Publication.project, Pages.project]
      using other s (.inl rfl)
  | SessionExited s =>
    simpa [Op.rows, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Publication.project, Pages.project]
      using other s (.inr (.inl rfl))
  | SessionChanged s =>
    have seen : Publication.visible m s.id = true := sound
    have different : s.id ≠ id := fun eq => other s (.inr (.inr ⟨rfl, eq ▸ seen⟩)) eq
    simpa [Op.rows, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Publication.project, Pages.project]
      using different
  | _ => rfl

theorem Pairs.rows {id ops xs} (h : Pairs id ops xs) (sound : ∀ op ∈ ops, op.sound)
    (others : ∀ m e, .event m e ∈ xs → ExitChoice.Other id m e)
    (key : ∀ c, .summary c ∈ xs → (Pages.project c.sent).id = id) :
    ops.flatMap (Op.rows id) = ExitChoice.rows xs := by
  induction h with
  | nil => rfl
  | @summary ops xs m cut _ c map at_ ih =>
    have tail := ih (fun op h => sound op (.tail _ h)) (fun m e h => others m e (.tail _ h))
      (fun c h => key c (.tail _ h))
    rw [List.flatMap_cons, tail]
    change _ = ⟨c.source.cut, false, Pages.project c.sent⟩ :: ExitChoice.rows xs
    cases c.kind <;>
      simp [Op.rows, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, Publication.project,
        ExitChoice.Kind.event, key c (.head _), at_]
  | event _ cut m e ih =>
    have tail := ih (fun op h => sound op (.tail _ h)) (fun m e h => others m e (.tail _ h))
      (fun c h => key c (.tail _ h))
    rw [List.flatMap_cons, tail, quiet (others m e (.head _)) (sound _ (.head _))]
    rfl
  | suppressed _ m e ih =>
    exact ih (fun op h => sound op (.tail _ h)) (fun m e h => others m e (.tail _ h))
      (fun c h => key c (.tail _ h))
  | @page ops xs _ cut p ih =>
    have tail := ih (fun op h => sound op (.tail _ h))
      (fun m e h => others m e (List.mem_append_right _ h))
      (fun c h => key c (List.mem_append_right _ h))
    rw [List.flatMap_cons, tail, ← pageRows]
    simp [ExitChoice.rows]

variable {r : Registry} {limit : Nat} {encode : Publication.Encoder}

structure Logged (w : World) : Prop where
  rows : ∀ id, observations id w.log = w.ops.flatMap (Op.rows id)
  sound : ∀ op ∈ w.ops, op.sound

theorem observationsAppend (id : String) (xs ys : List Entry) :
    observations id (xs ++ ys) = observations id xs ++ observations id ys := by simp [observations]

theorem allowed {m s ws e receipt t next}
    (call : Publication.publish r m encode s ws e = ok (some receipt, t, next)) :
    V2.Publication.allow (Publication.visible m) (Publication.project e) = true := by
  cases h : V2.Publication.allow (Publication.visible m) (Publication.project e) with
  | true => rfl
  | false =>
    exfalso
    cases e <;> simp [V2.Publication.allow, Publication.project, Pages.project] at h
    rw [Publication.suppress r m encode ws _ h] at call
    simp at call

theorem Logged.step {a b : World} (good : Good r encode a) (h : Logged a)
    (step : Step r limit encode a b) : Logged b := by
  obtain ⟨_, valid⟩ := good.journal
  cases step with
  | @publish m e receipt t next cut room call =>
    obtain ⟨same, _⟩ := published valid room.sequence room.bytes room.slots room.frame call
    constructor
    · intro id
      simp only [World.published, observationsAppend, List.flatMap_append, h.rows]
      simp [observations, eventEntry, Op.rows, V2.Refresh.change, V2.Summary.observe]
    · intro op mem
      rcases List.mem_append.mp mem with old | new
      · exact h.sound op old
      · obtain rfl := List.mem_singleton.mp new
        exact (same ▸ allowed call :)
  | suppressed call =>
    refine ⟨fun id => by simp [h.rows, Op.rows], fun op mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact h.sound op old
    · obtain rfl := List.mem_singleton.mp new
      trivial
  | @subscribe key id p view page last flag next c bytes cut accepted tokens sequence room paged call first packet =>
    obtain ⟨o, l, _, _, trace, _⟩ := called valid sequence room call
    have head : c = Journal.firstCall id p (a.peers key).active o l page
        (Journal.decision r a.frames (a.peers key).active p) := by
      rw [trace] at first
      simpa using first.symm
    constructor
    · intro sid
      simp only [World.answered, observationsAppend, List.flatMap_append, h.rows, head, rowsCall]
      split <;> simp [observations, Op.rows, V2.Summary.observe, Refresh.read, Journal.replyFor]
    · intro op mem
      rcases List.mem_append.mp mem with old | new
      · exact h.sound op old
      · split at new
        · obtain rfl := List.mem_singleton.mp new
          trivial
        · simp at new
  | list cut accepted call packet =>
    constructor
    · intro id
      simp only [World.paged, observationsAppend, List.flatMap_append, h.rows]
      simp [observations, listEntry, Op.rows, V2.Summary.observe, V2.Refresh.listed, Pages.page]
    · intro op mem
      rcases List.mem_append.mp mem with old | new
      · exact h.sound op old
      · obtain rfl := List.mem_singleton.mp new
        trivial

theorem Logged.steps {a b : World} (good : Good r encode a) (h : Logged a)
    (steps : Steps r limit encode a b) : Logged b := by
  induction steps with
  | refl => exact h
  | tail prior step ih => exact ih.step (good.steps prior) step

theorem Reader.logged {w n seen} (h : Reader r limit encode w n seen) : Logged w := by
  induction h with
  | start initial => exact ⟨fun _ => by simp [initial.log, initial.ops, observations], by simp [initial.ops]⟩
  | idle prior steps ih => exact ih.steps prior.applied.1 steps
  | connect prior opens _ _ steps _ _ _ ih =>
    have good := prior.applied.1
    exact (ih.step good opens.isStep).steps (good.step opens.isStep) steps

theorem selectRow {history previous requests row} (h : row ∈ V2.Summary.select history previous requests) :
    ∃ i, row.row = (history i).view false := by
  induction requests generalizing previous with
  | nil => simp [V2.Summary.select] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, rfl⟩
    · exact ih h

theorem selectedKey {id history finish xs} (ok : Selected id history finish xs) :
    ∀ c, .summary c ∈ xs → (Pages.project c.sent).id = id := by
  intro c mem
  have here : (⟨c.source.cut, false, Pages.project c.sent⟩ : V2.Summary.Observation) ∈ ExitChoice.rows xs :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  rw [ok.chosen] at here
  obtain ⟨i, eq⟩ := selectRow here
  exact (congrArg V2.Session.id eq).trans (ok.key i)

theorem Logged.follows {w id history finish xs} (h : Logged w) (pairs : Pairs id w.ops xs)
    (chosen : Selected id history finish xs) :
    V2.Summary.Follows history 0 (observations id w.log) := by
  rw [h.rows, pairs.rows h.sound chosen.others (selectedKey chosen), chosen.chosen]
  exact (V2.Summary.selected history (Nat.le_refl 0) chosen.ready).1

theorem Reader.selected {w n seen id history finish xs} (h : Reader r limit encode w n seen)
    (pairs : Pairs id w.ops xs) (chosen : Selected id history finish xs) :
    V2.Summary.Follows history 0 (observations id seen) :=
  h.follows (h.logged.follows pairs chosen)

end SummaryQueue

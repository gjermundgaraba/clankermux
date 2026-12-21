import V2.RefreshView
import V2.Identity

namespace V2.ExitOrder

open Publication

def result (id : String) : Publication.Event → Option Session
  | .sessionExited s => if s.id = id then some s else none
  | _ => none

def Prior (id : String) (launched : Bool) (events : List Publication.Event) : Prop :=
  if launched then
    ∃ s, events.filterMap (result id) = [s] ∧ s.id = id ∧ Publication.Event.valid (.sessionExited s)
  else events.filterMap (result id) = []

def Quiet (id : String) (e : Publication.Event) : Prop :=
  e ≠ .sessionRemoved id ∧ ∀ s, Refresh.mutation e = .upsert s → s.id ≠ id

def Contract (id : String) (launched : Bool) (events : List Publication.Event) : Prop :=
  ∀ before after, events = before ++ .sessionRemoved id :: after →
    Prior id launched before ∧ ∀ e ∈ after, Quiet id e

theorem absent {id launched events before after} (safe : Contract id launched events)
    (cut : events = before ++ .sessionRemoved id :: after) (v : Refresh.View) :
    ((.sessionRemoved id :: after : List Publication.Event).foldl
      (fun w e => Refresh.apply w (Refresh.mutation e)) v) id = none := by
  have rest := (safe before after cut).2
  let initial := Refresh.apply v (.remove id)
  have gone : initial id = none := by simp [initial, Refresh.apply]
  change (after.foldl _ initial) id = none
  clear cut
  clear_value initial
  induction after generalizing initial with
  | nil => exact gone
  | cons e es ih =>
    have no := (rest e (by simp)).2
    rw [List.foldl_cons]
    apply ih (fun x h => rest x (List.mem_cons_of_mem _ h))
    cases h : Refresh.mutation e with
    | upsert s => simp [Refresh.apply, Refresh.insert, Ne.symm (no s h), gone]
    | remove other => simp [Refresh.apply, gone]
    | other => exact gone

private theorem extend {id launched events e} (safe : Contract id launched events)
    (earlier : e = .sessionRemoved id → Prior id launched events)
    (later : .sessionRemoved id ∈ events → Quiet id e) :
    Contract id launched (events ++ [e]) := by
  intro before after cut
  rcases List.eq_nil_or_concat after with rfl | ⟨tail, last, rfl⟩
  · have same := List.append_inj_right' cut rfl
    simp at same
    subst e
    cases List.append_cancel_right cut
    exact ⟨earlier rfl, by simp⟩
  · rw [List.concat_eq_append] at cut ⊢
    rw [← List.cons_append, ← List.append_assoc] at cut
    have same := List.append_inj_right' cut rfl
    simp at same
    subst last
    cases (List.append_cancel_right cut).symm
    obtain ⟨ok, clean⟩ := safe before tail rfl
    exact ⟨ok, by simpa [or_imp, forall_and] using And.intro clean (later (by simp))⟩

inductive Phase where
  | running | publishing | finished | loaded
  deriving DecidableEq

inductive Place where
  | listed | taken | removed
  deriving DecidableEq

structure Cut where
  phase : Phase
  ticket : Bool
  place : Place

abbrev Offer := (String → Bool) × Publication.Event

def accepted (xs : List Offer) := (xs.filter (fun p => allow p.1 p.2)).map Prod.snd

def Ordinary (id : String) : Publication.Event → Prop
  | .sessionCreated s | .sessionExited s => s.id ≠ id
  | .sessionRemoved key => key ≠ id
  | _ => True

inductive Run (id : String) (launched : Bool) : Cut → List Offer → Prop
  | initial : Run id launched ⟨if launched then .running else .loaded, false, .listed⟩ []
  | created (here : launched = true) (v : String → Bool) (s : Session) (same : s.id = id) :
      Run id launched ⟨.running, false, .listed⟩ [(v, .sessionCreated s)]
  | beginEnd {c xs} (prev : Run id launched c xs) (live : c.phase = .running) :
      Run id launched {c with phase := .publishing} xs
  | permit {c xs} (prev : Run id launched c xs) (check : c.phase ≠ .running) :
      Run id launched {c with ticket := true} xs
  | take {c xs} (prev : Run id launched c xs) (due : c.ticket)
      (free : c.phase ≠ .publishing) (present : c.place = .listed) :
      Run id launched {c with place := .taken} xs
  | offer {c xs v e} (prev : Run id launched c xs) (other : Ordinary id e)
      (visible : v id = decide (c.place = .listed)) :
      Run id launched c (xs ++ [(v, e)])
  | finish {c xs} (prev : Run id launched c xs) (held : c.phase = .publishing)
      (v : String → Bool) (s : Session) (same : s.id = id) (valid : Publication.Event.valid (.sessionExited s)) :
      Run id launched {c with phase := .finished} (xs ++ [(v, .sessionExited s)])
  | remove {c xs} (prev : Run id launched c xs) (won : c.place = .taken) (v : String → Bool) :
      Run id launched {c with place := .removed} (xs ++ [(v, .sessionRemoved id)])

private structure Sound (id : String) (launched : Bool) (c : Cut) (events : List Publication.Event) : Prop where
  origin : (c.phase = .loaded) ↔ launched = false
  checked : c.ticket → c.phase ≠ .running
  locked : c.phase = .running ∨ c.phase = .publishing → c.place = .listed
  complete : Prior id (decide (c.phase = .finished)) events
  sent : .sessionRemoved id ∈ events → c.place = .removed
  safe : Contract id launched events

private theorem Sound.prior {id launched c events} (ok : Sound id launched c events)
    (stopped : c.phase ≠ .running) (free : c.phase ≠ .publishing) : Prior id launched events := by
  have eq : decide (c.phase = .finished) = launched := by
    have h := ok.origin
    cases hphase : c.phase <;> grind
  exact eq ▸ ok.complete

private theorem ordinary {id e} (other : Ordinary id e) {v : String → Bool} (yes : allow v e) :
    result id e = none ∧ e ≠ .sessionRemoved id ∧ (v id = false → Quiet id e) := by
  cases e <;> simp_all [allow, Ordinary, Quiet, result, Refresh.mutation]
  grind

private theorem sound {id launched c xs} (run : Run id launched c xs) :
    Sound id launched c (accepted xs) := by
  induction run with
  | initial =>
    cases launched <;> constructor <;> simp [accepted, Contract, Prior]
  | created here =>
    subst launched
    constructor <;> simp [accepted, allow, Prior, result, Contract]
    intro before after h
    have bad : Publication.Event.sessionRemoved id ∈ before ++ .sessionRemoved id :: after := by simp
    simp [← h] at bad
  | beginEnd prev live ok =>
    exact ⟨by simp [← ok.origin, live], fun _ => by simp,
      fun _ => ok.locked (.inl live), by simpa [live] using ok.complete, ok.sent, ok.safe⟩
  | permit prev check ok =>
    exact ⟨ok.origin, fun _ => check, ok.locked, ok.complete, ok.sent, ok.safe⟩
  | take prev due free present ok =>
    exact ⟨ok.origin, ok.checked, fun h => False.elim (h.elim (ok.checked due) free),
      ok.complete, fun h => by have := ok.sent h; grind, ok.safe⟩
  | @offer c xs v e prev other visible ok =>
    by_cases yes : allow v e
    · obtain ⟨skip, diff, quiet⟩ := ordinary other yes
      have gone (h : .sessionRemoved id ∈ accepted xs) := ok.sent h
      simp only [accepted, List.filter_append, List.filter_cons, yes, ite_true,
        List.filter_nil, List.map_append, List.map_cons, List.map_nil]
      refine ⟨ok.origin, ok.checked, ok.locked, ?_, ?_, extend ok.safe (fun h => (diff h).elim) ?_⟩
      · simpa [Prior, skip, accepted] using ok.complete
      · simpa [accepted, Ne.symm diff] using ok.sent
      · exact fun h => quiet (by simp [visible, gone h])
    · simpa [accepted, yes] using ok
  | @finish c xs prev held v s same valid ok =>
    have here := ok.locked (.inr held)
    have empty : (accepted xs).filterMap (result id) = [] := by simpa [Prior, held] using ok.complete
    simp only [accepted, List.filter_append, List.map_append]
    change Sound _ _ _ (accepted xs ++ [.sessionExited s])
    refine ⟨by simp [← ok.origin, held], fun _ => by simp, by simp, ?_, ?_,
      extend ok.safe (by simp) (fun h => ?_)⟩
    · exact ⟨s, by simp [empty, result, same], same, valid⟩
    · simpa using ok.sent
    · have := ok.sent h; grind
  | @remove c xs prev won v ok =>
    have no : ¬ (c.phase = .running ∨ c.phase = .publishing) := fun h => by
      have := ok.locked h; grind
    have done := ok.prior (fun h => no (.inl h)) (fun h => no (.inr h))
    simp only [accepted, List.filter_append, List.map_append]
    change Sound _ _ _ (accepted xs ++ [.sessionRemoved id])
    refine ⟨ok.origin, ok.checked, fun h => (no h).elim, ?_, fun _ => rfl,
      extend ok.safe (fun _ => done) (fun h => ?_)⟩
    · simpa only [Prior, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, result, List.append_nil] using ok.complete
    · have := ok.sent h; grind

theorem beforeTake {id launched c xs} (run : Run id launched c xs) (due : c.ticket)
    (free : c.phase ≠ .publishing) (latest : Nat) :
    Prior id launched ((publications latest xs).map Numbered.event) := by
  rw [(ordered latest xs).1]
  exact (sound run).prior ((sound run).checked due) free

theorem order {id launched c xs} (run : Run id launched c xs) (latest : Nat) :
    let ys := publications latest xs
    ys.map Numbered.seq = List.range' (latest + 1) ys.length ∧
    Contract id launched (ys.map Numbered.event) := by
  exact ⟨(ordered latest xs).2, (ordered latest xs).1.symm ▸ (sound run).safe⟩

theorem fresh {prior id} {disk : Identity.Disk} (s : Session) (old : id ∈ prior ∨ id ∈ disk.loaded)
    (draw : Identity.Assigns prior (Identity.Disk.keys disk) [s.id]) :
    Ordinary id (.sessionCreated s) := by
  obtain ⟨unused, absent, _⟩ := Identity.separate disk prior s.id draw
  change s.id ≠ id
  rintro rfl
  exact old.elim unused absent

theorem race (s : Session) (v : String → Bool) (valid : Publication.Event.valid (.sessionExited s)) :
    let id := s.id
    let c : Cut := ⟨.publishing, true, .listed⟩
    Run id true c [] ∧ ¬ (c.phase ≠ .publishing) ∧
      Run id true ⟨.finished, true, .removed⟩ [(v, .sessionExited s), (v, .sessionRemoved id)] := by
  intro id c
  have admitted : Run id true c [] := (Run.initial.beginEnd rfl).permit (by simp)
  exact ⟨admitted, fun h => h rfl,
    ((admitted.finish rfl v s rfl valid).take rfl (by simp) rfl).remove rfl v⟩

theorem startup (id : String) (v : String → Bool) :
    Run id false ⟨.loaded, true, .removed⟩ [(v, .sessionRemoved id)] := by
  have loaded : Run id false ⟨.loaded, false, .listed⟩ [] := .initial
  exact ((loaded.permit (by simp)).take rfl (by simp) rfl).remove rfl v

end V2.ExitOrder

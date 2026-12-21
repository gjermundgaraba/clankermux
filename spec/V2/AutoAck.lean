import V2.Program
import V2.RefreshTrace

namespace V2.Client.AutoAck

inductive Screen where
  | unavailable | restoring (row : Option Session) | attached | exited

def Screen.shown : Screen → Bool
  | .attached | .exited => true
  | _ => false

structure Mount where
  opted : Bool
  focused : Bool
  live : Bool
  session : Option String
  screen : Screen
  discovery : Option Refresh.Worker

inductive Input where
  | focus (on : Bool)
  | described (row : Session)
  | ready
  | event (e : Publication.Numbered)
  | replace (session : Option String) (live : Bool)
  | exited
  | closed
  | reply (ticket : Nat) (marked : Option (List String))

def latest (id : String) (prior : Option Session) (e : Publication.Numbered) : Option Session :=
  Refresh.apply (fun _ => prior) (Refresh.mutation e.event) id

def during (m : Mount) (e : Publication.Numbered) : Screen :=
  match m.screen, m.session, m.discovery with
  | .restoring row, some id, some _ => .restoring (latest id row e)
  | _, _, _ => m.screen

def advance (m : Mount) : Input → Mount
  | .focus b => {m with focused := b}
  | .described s => if m.session = some s.id then {m with screen := .restoring (some s)} else m
  | .ready => match m.screen with
    | .restoring _ => {m with screen := .attached}
    | _ => m
  | .event e => {m with screen := during m e, discovery := m.discovery.map (Refresh.publish · (Refresh.change e))}
  | .replace id live => {m with session := id, live, screen := .unavailable}
  | .closed => {m with screen := .unavailable}
  | .exited => if m.screen.shown then {m with screen := .exited} else m
  | .reply .. => m

def lead (s : Session) := s.attention.map fun a => (a.record, a.state)

def observation (w : Refresh.Worker) (e : Publication.Numbered) : Option Session :=
  match e.event with
  | .programStatusChanged id r .report =>
    (w.sessions id).filter fun s =>
      e.seq > w.cursor.seq && Program.target none r &&
        lead s == some (r.id,r.state)
  | other =>
    match Refresh.mutation other with
    | .upsert s => if (w.sessions s.id).bind lead = lead s then none else some s
    | _ => none

def cached (m : Mount) := m.discovery.bind fun w => m.session.bind w.sessions

def eligible (m : Mount) (s : Session) : Bool :=
  m.opted && m.focused && m.live && m.session == some s.id &&
    m.screen.shown &&
    s.attention.any (Program.ackable ·.state)

def cause (m : Mount) : Input → Option Session
  | .focus true => if m.focused then none else cached m
  | .ready => match m.screen with
    | .restoring row => row
    | _ => none
  | .event e => m.discovery.bind (observation · e)
  | _ => none

inductive Slot where
  | idle
  | pending (ticket : Nat) (queued : Bool)
  deriving DecidableEq, Repr

def fresh (m : Mount) (i : Input) :=
  (cause m i).filter (eligible (advance m i))

def start (ticket : Nat) : Option Session → Slot × Option (Nat × String)
  | none => (.idle,none)
  | some s => (.pending ticket false,some (ticket,s.id))

def step (m : Mount) (q : Slot) (ticket : Nat) (i : Input) : Slot × Option (Nat × String) :=
  match i with
  | .replace .. => (.idle,none)
  | .reply t reply =>
    match q with
    | .pending active queued =>
      if t ≠ active then (q,none)
      else if queued && reply.isSome then start ticket ((cached m).filter (eligible m))
      else (.idle,none)
    | .idle => (q,none)
  | _ =>
    match q with
    | .idle => start ticket (fresh m i)
    | .pending active queued => (.pending active (queued || (fresh m i).isSome),none)

def run (m : Mount) (q : Slot) (n : Nat) : List Input → Slot × List (Nat × String)
  | [] => (q,[])
  | i :: is =>
    let (next, sent) := step m q n i
    let (last, rest) := run (advance m i) next (n+1) is
    (last, sent.toList ++ rest)

def causes (m : Mount) : List Input → Nat
  | [] => 0
  | i :: is => (fresh m i).isSome.toNat + causes (advance m i) is

def credit : Slot → Nat
  | .pending _ true => 1
  | _ => 0

theorem membership (m : Mount) (w : Refresh.Worker) (ids : Refresh.Catalog)
    (active : m.discovery = some w) (ok : Refresh.complete ids w.sessions)
    (e : Publication.Numbered) :
    ∃ next, (advance m (.event e)).discovery = some next ∧
      next.cursor = ⟨w.cursor.epoch,e.seq⟩ ∧
      Refresh.complete (Refresh.mutate ids (Refresh.mutation e.event)) next.sessions := by
  refine ⟨Refresh.publish w (Refresh.change e),?_,rfl,Refresh.live _ _ ok _⟩
  rw [advance,active];rfl

private theorem budget (m : Mount) (q : Slot) (n : Nat) (i : Input) :
    let out := step m q n i
    out.2.toList.length + credit out.1 ≤ credit q + (fresh m i).isSome.toNat := by
  cases i <;> cases q <;> simp only [step] <;> simp only [credit, start] <;>
    repeat' first | split | simp_all | omega

theorem bound (m : Mount) (q : Slot) (n : Nat) (xs : List Input) :
    let out := run m q n xs
    out.2.length + credit out.1 ≤ credit q + causes m xs := by
  induction xs generalizing m q n with
  | nil => simp [run,causes]
  | cons i is ih =>
    have one := budget m q n i
    have tail := ih (advance m i) (step m q n i).1 (n+1)
    simp only [run,causes,List.length_append] at *
    omega

theorem quiet (m : Mount) (q : Slot) (n : Nat) (i : Input) (xs : List Input)
    (sent : (step m q n i).2.isSome) (noCause : causes (advance m i) xs = 0) :
    (run (advance m i) (step m q n i).1 (n+1) xs).2 = [] := by
  have empty : credit (step m q n i).1 = 0 := by
    cases i <;> cases q <;> simp only [step,start] at * <;>
      repeat' first | split at * | simp_all [credit]
  have h := bound (advance m i) (step m q n i).1 (n+1) xs
  simp [empty,noCause] at h
  exact h.1

def within : Input → Bool
  | .reply .. | .replace .. => false
  | _ => true

theorem coalesced (m : Mount) (active : Nat) (queued : Bool) (n : Nat) (xs : List Input)
    (during : xs.all within) :
    run m (.pending active queued) n xs =
      (.pending active (queued || decide (0 < causes m xs)),[]) := by
  induction xs generalizing m queued n with
  | nil => simp [run,causes]
  | cons i is ih =>
    simp only [List.all_cons,Bool.and_eq_true] at during
    have stay : step m (.pending active queued) n i =
        (.pending active (queued || (fresh m i).isSome),none) := by
      cases i <;> first | rfl | simp [within] at during
    simp only [run,stay,ih _ _ _ during.2,causes]
    have any (b : Bool) (k : Nat) : decide (0 < b.toNat + k) = (b || decide (0 < k)) := by
      cases b <;> simp <;> omega
    simp [Bool.or_assoc]
    exact congrArg (queued || ·) (any _ _).symm

theorem settlement (m : Mount) (active n : Nat) (queued : Bool) (ids : List String) :
    step m (.pending active queued) n (.reply active (some ids)) =
      (if queued then start n ((cached m).filter (eligible m)) else (.idle,none)) ∧
    step m (.pending active queued) n (.reply active none) = (.idle,none) := by
  cases queued <;> simp [step]

theorem obsolete (m : Mount) (old active n : Nat) (queued : Bool)
    (reply : Option (List String)) (other : old ≠ active) :
    step m (.pending active queued) n (.reply old reply) = (.pending active queued,none) := by
  simp [step,other]

theorem permitted (m : Mount) (row : Session) (ok : eligible m row) :
    m.opted ∧ m.focused ∧ m.live ∧ m.session = some row.id ∧
    (m.screen.shown ∧ row.attention.any (Program.ackable ·.state)) := by
  simp [eligible] at ok
  grind

theorem gated (m : Mount) (q : Slot) (ticket : Nat) (i : Input) (t : Nat) (id : String)
    (sent : (step m q ticket i).2 = some (t,id)) :
    let source := match i with | .reply .. => cached m | _ => cause m i
    t = ticket ∧ ∃ row, source = some row ∧ row.id = id ∧ eligible (advance m i) row := by
  have gate (a : Mount) (s : Option Session)
      (h : (start ticket (s.filter (eligible a))).2 = some (t,id)) :
      t = ticket ∧ ∃ row, s = some row ∧ row.id = id ∧ eligible a row := by
    cases s with
    | none => contradiction
    | some s =>
      simp [Option.filter] at h
      split at h <;> simp [start] at h
      exact ⟨h.1.symm,s,rfl,h.2,by assumption⟩
  cases i <;> cases q <;> simp only [step] at sent <;>
    try first | exact gate _ _ sent | contradiction
  split at sent
  · contradiction
  split at sent
  · exact gate m _ sent
  · contradiction

namespace Example

def row (id : String) (state : ProgramState) : Session :=
  ⟨id,"",.running,["sh"],"/",none,80,24,"","/",.keep,"",none,none,⟨0,0⟩,[],none,none,
    some {record := "d",state},⟨.fixed,none⟩⟩

def done := row "s" .done
def clear := {done with attention := none}
def hub : Refresh.Worker := ⟨⟨"epoch",1⟩,Refresh.insert Refresh.empty done,.ready⟩
def watching : Mount := ⟨true,true,true,some "s",.attached,some hub⟩

def change (seq : Nat) (s : Session) : Input := .event ⟨seq,.sessionChanged s⟩
def reported (seq : Nat) (record : String) (state : ProgramState) : Input :=
  .event ⟨seq,.programStatusChanged "s"
    {id := record, state, seen := some false, updatedAt := "now"} .report⟩

def report (seq : Nat) := reported seq "d" .done

theorem stale (ids : List String) :
    run {watching with focused := false} .idle 0
      [change 2 clear,.focus true,change 3 done,.reply 2 (some ids),.focus true,
       change 4 {done with label := "other"}] = (.idle,[(2,"s")]) := by rfl

theorem focus :
    run {watching with focused := false} .idle 0
      [.focus true,.focus false,.focus true,.reply 0 (some []),.focus true,.reply 3 (some [])] =
      (.idle,[(0,"s"),(3,"s")]) := by rfl

theorem repeated :
    run watching (.pending 0 false) 1
      [report 2,report 3,.reply 0 (some []),.reply 3 (some ["d"]),report 3,report 4] =
      (.pending 6 false,[(3,"s"),(6,"s")]) := by rfl

theorem changes :
    let other := {done with attention := some {record := "e", state := .done}}
    run watching .idle 0 [reported 2 "e" .done,reported 3 "d" .error,change 4 other,
      change 5 {other with attention := some {record := "e", state := .error}},.reply 2 (some [])] =
      (.pending 4 false,[(2,"s"),(4,"s")]) := by rfl

theorem switch (old : Option (List String)) (queued : Bool) :
    run watching (.pending 0 queued) 1
      [.replace (some "t") true,.described (row "t" .done),.ready,.reply 0 old,
       change 2 (row "t" .error),.reply 3 (some []),.reply 6 (some [])] =
      (.idle,[(3,"t"),(6,"t")]) ∧
    run watching .idle 0 [report 2,.replace (some "s") true,.described done,.ready,
      .reply 0 old,report 3,.reply 3 (some [])] =
      (.pending 6 false,[(0,"s"),(3,"s"),(6,"s")]) := by exact ⟨rfl,rfl⟩

theorem reopen :
    let opening := [.replace (some "s") true, change 2 clear, change 3 done, report 4]
    let blocked := row "s" .blocked
    run watching .idle 0 (opening ++ [.described done,.ready]) = (.pending 5 false,[(5,"s")]) ∧
    run watching .idle 0 (opening ++ [.described blocked,.ready]) = (.idle,[]) ∧
    run watching .idle 0 (opening ++ [.focus false,.described done,.ready]) = (.idle,[]) ∧
    run watching .idle 0 (opening ++ [.replace none false]) = (.idle,[]) ∧
    run {watching with screen := .unavailable, discovery := none} .idle 0 [.described done,.ready] =
      (.pending 1 false,[(1,"s")]) ∧
    run watching .idle 0 [.exited,report 2] = (.pending 1 false,[(1,"s")]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem intervening :
    let blocked := row "s" .blocked
    run watching .idle 0 [.described done,change 2 blocked,.ready] = (.idle,[]) ∧
    run watching .idle 0 [.described blocked,change 2 done,.ready] = (.pending 2 false,[(2,"s")]) ∧
    run watching .idle 0 [.described done,.event ⟨2,.sessionRemoved "s"⟩,.ready] = (.idle,[]) ∧
    run watching .idle 0 [.described blocked,report 2,change 3 (row "t" .done),.ready] = (.idle,[]) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Example

end V2.Client.AutoAck

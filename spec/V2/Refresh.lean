import V2.Pages
import V2.Publication

namespace V2.Refresh

structure Subscription where
  epoch : String
  latest : Nat
  sessions : Option (List Session)
  next : Option String
  gap : Bool
  deriving DecidableEq, Repr

structure Listed where
  after : Option String
  sessions : List Session
  next : Option String
  latest : Nat
  deriving DecidableEq, Repr

inductive Mutation where
  | upsert (session : Session)
  | remove (id : String)
  | other
  deriving DecidableEq, Repr

structure Change where
  seq : Nat
  mutation : Mutation
  deriving DecidableEq, Repr

inductive Step where
  | subscribe (reply : Subscription)
  | list (reply : Listed)
  | event (change : Change)
  deriving DecidableEq, Repr

def subscription (epoch : String) (cut : Journal.Cut) : Pages.Page ⊕ Bool → Subscription
  | .inl page => ⟨epoch, cut.latest, some page.sessions, page.next, false⟩
  | .inr gap => ⟨epoch, cut.latest, none, none, gap⟩

def listed (after : Option String) (cut : Journal.Cut) (page : Pages.Page) : Listed :=
  ⟨after, page.sessions, page.next, cut.latest⟩

def mutation : Publication.Event → Mutation
  | .sessionCreated s | .sessionChanged s | .sessionExited s => .upsert s
  | .sessionRemoved id => .remove id
  | _ => .other

def change (e : Publication.Numbered) : Change := ⟨e.seq, mutation e.event⟩

def body (page : Pages.Page) : Journal.Decision → Option (Pages.Page ⊕ Bool)
  | .invalidRequest => none
  | .page => some (.inl page)
  | .gap => some (.inr true)
  | .resume _ => some (.inr false)

def first (epoch : String) (cut : Journal.Cut) (page : Pages.Page) (decision : Journal.Decision) :=
  (body page decision).map (subscription epoch cut)

def sequence : Step → Option Nat
  | .event event => some event.seq
  | _ => none

def At (epoch : String) (latest : Nat) : Step → Prop
  | .subscribe r => r.epoch = epoch ∧ r.latest = latest ∧ r.sessions.isSome ∧ r.gap = false
  | .list r => r.latest = latest
  | .event e => e.seq = latest + 1

def Ordered (epoch : String) (latest : Nat) : List Step → Prop
  | [] => True
  | step :: rest =>
    At epoch latest step ∧ Ordered epoch (latest + (sequence step).toList.length) rest

theorem boundary {epoch latest xs ys} :
    Ordered epoch latest (xs ++ ys) ↔
      Ordered epoch latest xs ∧ Ordered epoch (latest + (xs.filterMap sequence).length) ys := by
  induction xs generalizing latest with
  | nil => simp [Ordered]
  | cons x xs ih =>
    simp only [List.cons_append, Ordered, ih]
    cases h : sequence x <;> simp [h, and_assoc, Nat.add_right_comm, Nat.add_assoc]

theorem numbered {epoch latest xs} (h : Ordered epoch latest xs) :
    xs.filterMap sequence = List.range' (latest + 1) (xs.filterMap sequence).length := by
  induction xs generalizing latest with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨atCut, rest⟩ := h
    cases x with
    | subscribe | list => exact ih rest
    | event e =>
      change e.seq = latest + 1 at atCut
      change e.seq :: xs.filterMap sequence =
        List.range' (latest + 1) ((xs.filterMap sequence).length + 1)
      rw [List.range'_succ, atCut, ← ih (latest := latest + 1) rest]

theorem listCut {epoch latest xs ys} {reply : Listed}
    (h : Ordered epoch latest (xs ++ .list reply :: ys)) :
    reply.latest = latest + (xs.filterMap sequence).length ∧ Ordered epoch reply.latest ys := by
  obtain ⟨_, atCut, rest⟩ := boundary.mp h
  change reply.latest = _ at atCut
  exact ⟨atCut, by rw [atCut]; exact rest⟩

theorem excludes {rows : Pages.Registry} (ordered : Pages.Ordered rows)
    {id : String} (gone : ∀ row ∈ rows, row.1 = id → Pages.terminal row.2 = none)
    (size : Session → Nat) (count budget : Nat) (after : Option String) :
    ∀ s ∈ (Pages.list size count budget rows after).sessions, s.id ≠ id := by
  obtain ⟨_, tail, split, _⟩ := Pages.bounds size count budget rows after
  intro s mem same
  obtain ⟨row, member, _, actual, visible, rfl⟩ :=
    (Pages.membership rows after s).mp (by rw [split]; exact List.mem_append_left _ mem)
  have key := ordered.matchesKey row member actual visible
  have absent := gone row member (key.symm.trans same)
  rw [absent] at visible
  contradiction

end V2.Refresh

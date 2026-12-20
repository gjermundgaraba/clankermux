module
public import V2.Writer
@[expose] public section

namespace V2.Writer

structure Delta (α : Type) where
  writer : Nat
  value : α
  accepted : Bool
  deriving DecidableEq, Repr

def Delta.matches {α : Type} (d : Delta α) (writer : Nat) (value : α)
    (observed : Option Bool) : Prop :=
  d.writer = writer ∧ d.value = value ∧ ∀ b ∈ observed, d.accepted = b

def Delta.map {α β : Type} (f : α → β) (d : Delta α) : Delta β :=
  ⟨d.writer, f d.value, d.accepted⟩

variable {α : Type}

def acceptedFor (writer : Nat) (encode : α → List UInt8) (d : Delta α) : Option Item :=
  if d.writer = writer ∧ d.accepted then some ⟨encode d.value, false⟩ else none

inductive Traffic (writer maxFrame : Nat) (encode : α → List UInt8) (start : Queue) :
    List (Delta α) → Queue → Prop where
  | empty : Traffic writer maxFrame encode start [] start
  | sendHere {ds q} (prior : Traffic writer maxFrame encode start ds q)
      (value : α) (rx : Bool) (allowed : q.allowsTx rx) :
      Traffic writer maxFrame encode start
        (ds ++ [⟨writer, value, (send maxFrame q.queued q.closing rx (encode value)).accepted⟩])
        (q.offer (send maxFrame q.queued q.closing rx (encode value)))
  | elsewhere {ds q} (prior : Traffic writer maxFrame encode start ds q)
      (delta : Delta α) (other : delta.writer ≠ writer) :
      Traffic writer maxFrame encode start (ds ++ [delta]) q
  | producer {ds q} (prior : Traffic writer maxFrame encode start ds q)
      (frame : List UInt8) (rx : Bool) (allowed : q.allowsTx rx) :
      Traffic writer maxFrame encode start ds (q.offer (send maxFrame q.queued q.closing rx frame))
  | last {ds q} (prior : Traffic writer maxFrame encode start ds q)
      (frame : List UInt8) (rx : Bool) (allowed : q.allowsTx rx) :
      Traffic writer maxFrame encode start ds (q.offer (sendLast q.queued q.closing rx frame))
  | closeRx {ds q} (prior : Traffic writer maxFrame encode start ds q) (live : q.progress = .more) :
      Traffic writer maxFrame encode start ds q.closeRx
  | finishRx {ds q} (prior : Traffic writer maxFrame encode start ds q) (live : q.progress = .more)
      (empty : q.pending = []) : Traffic writer maxFrame encode start ds q.finishRx
  | write {ds q x xs} (prior : Traffic writer maxFrame encode start ds q)
      (live : q.progress = .more) (head : q.pending = x :: xs) (wrote : Bool) :
      Traffic writer maxFrame encode start ds (q.write x wrote)

namespace Traffic

variable {writer maxFrame : Nat} {encode : α → List UInt8} {start q stop : Queue}
  {ds more : List (Delta α)}

theorem append (first : Traffic writer maxFrame encode start ds q)
    (later : Traffic writer maxFrame encode q more stop) :
    Traffic writer maxFrame encode start (ds ++ more) stop := by
  induction later with
  | empty => simpa using first
  | sendHere _ value rx allowed ih => simpa using ih.sendHere value rx allowed
  | elsewhere _ delta other ih => simpa using ih.elsewhere delta other
  | producer _ frame rx allowed ih => exact ih.producer frame rx allowed
  | last _ frame rx allowed ih => exact ih.last frame rx allowed
  | closeRx _ live ih => exact ih.closeRx live
  | finishRx _ live empty ih => exact ih.finishRx live empty
  | write _ live head wrote ih => exact ih.write live head wrote

theorem map {β : Type} (steps : Traffic writer maxFrame encode start ds q)
    (f : α → β) (g : β → List UInt8) (same : ∀ x, g (f x) = encode x) :
    Traffic writer maxFrame g start (ds.map (Delta.map f)) q := by
  induction steps with
  | empty => exact .empty
  | sendHere _ value rx allowed ih =>
    simpa [Delta.map, same] using ih.sendHere (f value) rx allowed
  | elsewhere _ delta other ih =>
    simpa using ih.elsewhere (delta.map f) other
  | producer _ frame rx allowed ih => exact ih.producer frame rx allowed
  | last _ frame rx allowed ih => exact ih.last frame rx allowed
  | closeRx _ live ih => exact ih.closeRx live
  | finishRx _ live empty ih => exact ih.finishRx live empty
  | write _ live head wrote ih => exact ih.write live head wrote

theorem run (steps : Traffic writer maxFrame encode start ds q) (valid : Run maxFrame start) :
    Run maxFrame q := by
  induction steps with
  | empty => exact valid
  | sendHere _ value rx allowed ih => exact ih.offer rx allowed (encode value)
  | elsewhere _ _ _ ih => exact ih
  | producer _ frame rx allowed ih => exact ih.offer rx allowed frame
  | last _ frame rx allowed ih => exact ih.last rx allowed frame
  | closeRx _ live ih => exact ih.closeRx live
  | finishRx _ live empty ih => exact ih.finishRx live empty
  | write _ live head wrote ih => exact ih.write live head wrote

theorem fifo (steps : Traffic writer maxFrame encode start ds q) :
    (start.accepted ++ ds.filterMap (acceptedFor writer encode)).Sublist q.accepted := by
  induction steps with
  | empty => simp
  | @sendHere ds q prior value rx allowed ih =>
    cases q.closing <;> cases rx <;>
      simp [acceptedFor, Queue.offer, send, ih]
    rw [← List.append_assoc]
    exact ih.append_right _
  | elsewhere _ delta other ih => simpa [acceptedFor, other] using ih
  | producer _ _ _ _ ih | last _ _ _ _ ih => exact ih.trans (List.sublist_append_left ..)
  | write _ _ _ _ ih | closeRx _ _ ih | finishRx _ _ _ ih => exact ih

theorem accounted (steps : Traffic writer maxFrame encode start ds q) (valid : Run maxFrame start) :
    (start.accepted ++ ds.filterMap (acceptedFor writer encode)).Sublist (q.written ++ q.pending) ∧
    q.written <+: q.accepted ∧ q.queued = q.refused + (q.pending.map charge).sum := by
  have r := steps.run valid
  exact ⟨by rw [← r.conservation.1]; exact steps.fifo, r.prefix, r.conservation.2⟩

end Traffic
end V2.Writer

namespace V2.Writer

theorem Run.terminal {m q} (steps : Run m q) (halt : q.progress ≠ .more) :
    q.receiverClosed = true := by
  induction steps with
  | start => exact (halt rfl).elim
  | offer _ _ _ _ ih | last _ _ _ _ ih => simp [Queue.offer, ih halt]
  | closeRx | finishRx => rfl
  | write =>
    simp only [Queue.write] at halt
    simp [Queue.write, halt]

def Refused {α : Type} (writer : Nat) (d : Delta α) : Prop :=
  d.writer = writer ∧ d.accepted = false

def StaysOff {α : Type} (writer : Nat) (a b : Delta α) : Prop :=
  Refused writer a → b.writer = writer → b.accepted = false

theorem Queue.sticky {q : Queue} {rx : Bool} (ok : q.allowsTx rx) (m : Nat) (f : List UInt8) :
    let o := send m q.queued q.closing rx f
    (q.blocked → o.accepted = false) ∧
    (o.accepted = false → (q.offer o).blocked) := by
  cases hc : q.closing <;> cases hr : q.receiverClosed <;> cases rx <;>
    simp [Queue.allowsTx, Queue.blocked, closed, send, hc, hr, Queue.offer] at ok ⊢

theorem Traffic.noReopen {α : Type} {key m encode start q} {ds : List (Delta α)}
    (steps : Traffic key m encode start ds q) :
    ds.Pairwise (StaysOff key) ∧
    (∀ d ∈ ds, Refused key d → q.blocked) := by
  induction steps with
  | empty => simp
  | @sendHere ds q _ value rx allowed ih =>
    obtain ⟨no, trips⟩ := Queue.sticky allowed m (encode value)
    rw [List.pairwise_append]
    refine ⟨⟨ih.1, by simp, ?_⟩, ?_⟩
    · intro a mem b only
      obtain rfl := List.mem_singleton.mp only
      exact fun blocked _ => no (ih.2 a mem blocked)
    · intro a mem blocked
      rcases List.mem_append.mp mem with old | last
      · exact trips (no (ih.2 a old blocked))
      · obtain rfl := List.mem_singleton.mp last
        exact trips blocked.2
  | elsewhere _ delta other ih =>
    simp [List.pairwise_append, ih.1, StaysOff, Refused, other] at ih ⊢
    intro d mem same
    exact ih d (mem.resolve_right (fun h => other (h ▸ same))) same
  | producer _ f _ allowed ih =>
    obtain ⟨no, trips⟩ := Queue.sticky allowed m f
    exact ⟨ih.1, fun d mem blocked => trips (no (ih.2 d mem blocked))⟩
  | last _ _ _ _ ih => exact ⟨ih.1, fun _ _ _ => rfl⟩
  | closeRx _ _ ih | finishRx _ _ _ ih =>
    exact ⟨ih.1, fun _ _ _ => by simp [Queue.blocked, closed, Queue.closeRx, Queue.finishRx]⟩
  | write _ _ _ _ ih =>
    refine ⟨ih.1, fun d mem blocked => ?_⟩
    have stopped := ih.2 d mem blocked
    simp [Queue.blocked, closed, Queue.write] at stopped ⊢
    exact stopped.imp_right Or.inl

end V2.Writer

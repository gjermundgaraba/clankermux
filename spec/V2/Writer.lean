module
@[expose] public section

namespace V2.Writer

def highWater : Nat := 262144

def paused (queued : Nat) : Bool := decide (highWater < queued)

def closed (closing receiverClosed : Bool) : Bool := closing || receiverClosed

def overLimit (maxFrame queued : Nat) : Bool := decide (highWater + 4 * maxFrame < queued)

structure Item where
  frame : List UInt8
  last : Bool
  deriving DecidableEq, Repr

structure Offer where
  attempt : Option Item
  accepted : Bool
  queued : Nat
  closing : Bool
  overflow : Bool
  deriving DecidableEq, Repr

def send (maxFrame queued : Nat) (closing receiverOpen : Bool) (frame : List UInt8) : Offer :=
  if closing then ⟨none, false, queued, true, false⟩
  else
    let after := queued + frame.length
    let overflow := overLimit maxFrame after
    ⟨some ⟨frame, false⟩, receiverOpen, after, overflow, overflow⟩

def sendLast (queued : Nat) (closing receiverOpen : Bool) (frame : List UInt8) : Offer :=
  ⟨if closing then none else some ⟨frame, true⟩, !closing && receiverOpen, queued, true, false⟩

inductive Progress where
  | more | finish | failed
  deriving DecidableEq, Repr

structure Drain where
  queued : Nat
  wake : Bool
  progress : Progress
  deriving DecidableEq, Repr

def exhausted (queued : Nat) : Drain := ⟨queued, false, .finish⟩

def drain (queued : Nat) (item : Item) (wrote : Bool) : Drain :=
  if !wrote then ⟨queued, false, .failed⟩
  else if item.last then exhausted queued
  else
    let left := queued - item.frame.length
    ⟨left, !paused left, .more⟩

inductive Shutdown where
  | abort | flush | flushThenAbort
  deriving DecidableEq, Repr

def disconnect (overflowSelected joinedInTime : Bool) : Shutdown :=
  if overflowSelected then .abort else if joinedInTime then .flush else .flushThenAbort

theorem overflow_iff (m n : Nat) (closing live : Bool) (f : List UInt8) :
    (send m n closing live f).overflow ↔ closing = false ∧ highWater + 4 * m < n + f.length := by
  cases closing <;> simp [send, overLimit]

theorem trip (m n : Nat) (live : Bool) (f : List UInt8)
    (h : highWater + 4 * m < n + f.length) :
    send m n false live f = ⟨some ⟨f, false⟩, live, n + f.length, true, true⟩ ∧
    paused (n + f.length) := by
  simp [send, overLimit, h, paused, show highWater < n + f.length by omega]

theorem wake_iff (n : Nat) (x : Item) (wrote : Bool) :
    (drain n x wrote).wake ↔ wrote ∧ x.last = false ∧ n ≤ highWater + x.frame.length := by
  cases wrote <;> cases h : x.last <;> simp [drain, exhausted, h, paused] <;> omega

def charge (x : Item) : Nat := if x.last then 0 else x.frame.length

structure Queue where
  accepted : List Item
  written : List Item
  pending : List Item
  queued : Nat
  refused : Nat
  closing : Bool
  progress : Progress
  receiverClosed : Bool

def Queue.initial : Queue := ⟨[], [], [], 0, 0, false, .more, false⟩

def Queue.allowsTx (q : Queue) (rx : Bool) : Prop := (q.closing || !rx || !q.receiverClosed) = true

def Queue.closeRx (q : Queue) : Queue := { q with receiverClosed := true }

def Queue.finishRx (q : Queue) : Queue := { q.closeRx with progress := .finish }

def Queue.blocked (q : Queue) := closed q.closing q.receiverClosed

def Queue.offer (q : Queue) (o : Offer) : Queue :=
  let added := if o.accepted then o.attempt.toList else []
  { q with
    queued := o.queued
    closing := o.closing
    receiverClosed := q.receiverClosed || (o.attempt.isSome && !o.accepted)
    refused := if o.accepted then q.refused else q.refused + (o.queued - q.queued)
    accepted := q.accepted ++ added
    pending := q.pending ++ added }

def Queue.write (q : Queue) (x : Item) (wrote : Bool) : Queue :=
  let d := drain q.queued x wrote
  { q with
    written := if wrote then q.written ++ [x] else q.written
    pending := if wrote then q.pending.tail else q.pending
    queued := d.queued
    progress := d.progress
    receiverClosed := q.receiverClosed || d.progress != .more }

inductive Run (m : Nat) : Queue → Prop where
  | start : Run m .initial
  | offer {q : Queue} (prior : Run m q) (rx : Bool) (allowed : q.allowsTx rx) (f : List UInt8) :
      Run m (q.offer (send m q.queued q.closing rx f))
  | last {q : Queue} (prior : Run m q) (rx : Bool) (allowed : q.allowsTx rx) (f : List UInt8) :
      Run m (q.offer (sendLast q.queued q.closing rx f))
  | closeRx {q : Queue} (prior : Run m q) (live : q.progress = .more) : Run m q.closeRx
  | finishRx {q : Queue} (prior : Run m q) (live : q.progress = .more) (empty : q.pending = []) :
      Run m q.finishRx
  | write {q : Queue} (prior : Run m q) (live : q.progress = .more)
      {x : Item} {xs : List Item} (head : q.pending = x :: xs) (wrote : Bool) :
      Run m (q.write x wrote)

theorem Run.conservation {m q} (r : Run m q) :
    q.accepted = q.written ++ q.pending ∧ q.queued = q.refused + (q.pending.map charge).sum := by
  induction r with
  | start => simp [Queue.initial]
  | @offer q _ rx _ f ih =>
    cases q.closing <;> cases rx <;>
      simp [Queue.offer, send, ih.1, charge, List.sum_append, Nat.add_assoc] <;> omega
  | @last q _ rx _ f ih =>
    cases q.closing <;> cases rx <;>
      simp [Queue.offer, sendLast, ih.1, charge, List.sum_append, ih.2]
  | closeRx _ _ ih | finishRx _ _ _ ih => exact ih
  | @write q _ _ x xs head wrote ih =>
    rw [head] at ih
    cases wrote <;> cases h : x.last <;>
      simp [Queue.write, drain, exhausted, h, ih.1, ih.2, head, charge] <;> omega

theorem Run.prefix {m q} (r : Run m q) : q.written <+: q.accepted :=
  ⟨q.pending, r.conservation.1.symm⟩

theorem Run.canWrite {m q} (r : Run m q)
    {x xs} (head : q.pending = x :: xs) :
    x.frame.length ≤ q.queued ∨ x.last = true := by
  have h := r.conservation.2
  by_cases e : x.last = true
  · exact Or.inr e
  simp [head, charge, e] at h
  omega

theorem interrupted :
    ∃ q, Run 1024 q ∧ q.progress = .failed ∧ q.written = [⟨[0], false⟩] ∧
      q.pending = [⟨[255], true⟩] ∧ q.queued = 0 := by
  have a := Run.offer (Run.start (m := 1024)) true rfl [0]
  have b := Run.write a rfl (x := ⟨[0], false⟩) (xs := []) rfl true
  have c := Run.last b true rfl [255]
  have d := Run.write c rfl (x := ⟨[255], true⟩) (xs := []) rfl false
  exact ⟨_, d, rfl, rfl, rfl, rfl⟩

end V2.Writer

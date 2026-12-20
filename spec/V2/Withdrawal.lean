import V2.Activation
import V2.Publication
import V2.AttachmentEnd

namespace V2.Withdrawal

def sizing (s : Session) : Size.State :=
  ⟨⟨s.cols, s.rows⟩, s.size.policy,
    s.attachments.map (fun a => ⟨a.channel, a.viewport⟩), s.size.owner⟩

def retain (s : Session) (id : Nat) : Session :=
  {s with attachments := s.attachments.filter (fun a => a.channel != id)
          size := {s.size with owner := if s.size.owner = some id then none else s.size.owner}}

def target (s : Session) (id : Nat) : Option Size.Dimensions :=
  if s.status == .running then (sizing (retain s id)).target else none

def requestPark (s : Session) (id : Nat) : Bool :=
  Activation.parkCandidate s.status (retain s id).attachments.length

theorem after (s : Session) (id : Nat) :
    (sizing s).close id (s.status == .running) =
      {sizing (retain s id) with current := (target s id).getD ⟨s.cols, s.rows⟩} := by
  by_cases owner : s.size.owner = some id <;> cases h : s.status <;> simp [sizing, Size.State.close, target, retain, h, owner,
    List.filter_map, Function.comp_def]

theorem candidate (s : Session) (id : Nat) :
    requestPark s id = true ↔ s.status = .running ∧ ∀ a ∈ s.attachments, a.channel = id := by
  simp [requestPark, Activation.parkCandidate, retain, List.filter_eq_nil_iff]

theorem left (s : Session) (id : Nat) :
    ∀ a ∈ (retain s id).attachments, a.channel ≠ id := by
  simp [retain]

theorem others (s : Session) (id : Nat) (a : AttachmentInfo) (present : a ∈ s.attachments)
    (other : a.channel ≠ id) :
    a ∈ (retain s id).attachments ∧ requestPark s id = false := by
  have keeps : a ∈ (retain s id).attachments := List.mem_filter.mpr ⟨present, by simp [other]⟩
  exact ⟨keeps, Bool.eq_false_iff.mpr fun yes => other (((candidate s id).mp yes).2 a present)⟩

theorem noResize {s : Session} {id : Nat} (last : requestPark s id) :
    target s id = none := by
  have empty : (retain s id).attachments = [] :=
    List.length_eq_zero_iff.mp (by simpa using (Bool.and_eq_true _ _ |>.mp last).2)
  simp [target, sizing, Size.State.target, empty, Size.smallest]

theorem removed (s : Session) (id : Nat) :
    Publication.close (retain s id) id (.closed .removed) = [.attachmentClosed s.id id "removed"] := by
  rfl

def published : AttachmentEnd.Winner → Publication.End
  | none => .disconnected
  | some (.error e _) => .error e
  | some (.closed r _) => .closed r

theorem suppress (s : Session) (id : Nat) (first : AttachmentEnd.Winner) :
    Publication.close s id (published first) = [.attachmentClosed s.id id (published first).reason] ↔
      ∃ msg, first = some (.closed .removed msg) := by
  rcases first with _ | (⟨_|_|_|_,_⟩ | _) <;> simp [Publication.close, published]

end V2.Withdrawal

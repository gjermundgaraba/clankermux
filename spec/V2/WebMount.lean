import V2.Colors
import V2.Stream

namespace V2.Client.WebMount

structure Local where
  terminal : Size.Dimensions
  viewport : Size.Report

def report (readOnly active : Bool) (viewport : Size.Report) : Option Size.Report :=
  if active && !readOnly then some viewport else none

inductive Change where
  | page (viewport : Size.Report)
  | marker (dimensions : Size.Dimensions)

def apply (s : Local) : Change → Local
  | .page r => { s with viewport := r }
  | .marker d => { s with terminal := d }

theorem sends (r : Size.Report) (readOnly active : Bool) :
    report readOnly active r = some r ↔ active ∧ ¬readOnly := by
  cases readOnly <;> cases active <;> simp [report]

theorem independent (s : Local) (r : Size.Report) (d : Size.Dimensions) :
    apply (apply s (.marker d)) (.page r) = apply (apply s (.page r)) (.marker d) ∧
      (apply s (.page r)).terminal = s.terminal ∧
      (apply s (.marker d)).viewport = s.viewport := ⟨rfl, rfl, rfl⟩

theorem markers (s : Local) (changes : List Change) :
    (changes.foldl apply s).terminal =
      changes.foldl (fun prior e => match e with
        | .marker d => d
        | .page _ => prior) s.terminal := by
  induction changes generalizing s with
  | nil => rfl
  | cons e rest ih => cases e <;> exact ih _

open Queries

abbrev Defaults := Kind → Color

def localDefaults (previous : Defaults) (profile : Option Profile) : Defaults :=
  match profile with
  | none => previous
  | some p => p.color

theorem sameDefaults (prior : Defaults) (session : Colors) (p : Profile) (k : Kind) :
    localDefaults prior (some p) k = ((session.report p).osc k none).query k ∧
    localDefaults prior none k = prior k :=
  ⟨(Queries.reset session p k).1.symm,rfl⟩

namespace Observed

def field (p : Profile) : Kind → Option Color
  | .foreground => p.foreground
  | .background => p.background
  | .cursor => p.cursor

def update (prior : Defaults) (p : Profile) (k : Kind) : Color :=
  (field p k).getD (prior k)

theorem missing (prior : Defaults) (p : Profile) (k : Kind)
    (absent : field p k = none) (changed : prior k ≠ fallback k) :
    update prior p k ≠ localDefaults prior (some p) k := by
  cases k <;> simp [field] at absent <;>
    simpa [update, field, localDefaults, Profile.color, absent] using changed

end Observed

inductive Scoped (Frame : Type) where
  | watching | offline
  | final (screen : Frame) (result : Exit)
  | detached

inductive Notice (Frame : Type) where
  | observed (screen : Frame) (result : Exit)
  | removed
  | disconnected
  | online
  | detach

variable {Frame : Type}

def step (s : Scoped Frame) : Notice Frame → Scoped Frame × Bool
  | .detach => (.detached, false)
  | event =>
    match s with
    | .watching =>
      match event with
      | .observed screen exit => (.final screen exit, false)
      | .removed => (.detached, false)
      | .disconnected => (.offline, false)
      | _ => (.watching, false)
    | .offline =>
      match event with
      | .online => (.watching, true)
      | _ => (.offline, false)
    | _ => (s, false)

def follow (s : Scoped Frame) : List (Notice Frame) → Scoped Frame × Bool
  | [] => (s, false)
  | event :: rest =>
    let (next,opened) := step s event
    let (last,later) := follow next rest
    (last,opened || later)

def releases : Notice Frame → Bool
  | .detach => true
  | _ => false

theorem keeps (screen : Frame) (result : Exit) (events : List (Notice Frame)) :
    follow .watching (.observed screen result :: events) =
      (if events.any releases then .detached else .final screen result, false) := by
  have detached (xs : List (Notice Frame)) : follow .detached xs = (.detached, false) := by
    induction xs with
    | nil => rfl
    | cons e rest ih => cases e <;> exact ih
  change follow (.final screen result) events = _
  induction events with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [follow, step, releases, ih, detached]

theorem before (screen : Frame) (result : Exit) :
    follow .watching [.disconnected, .online, .observed screen result] =
      (.final screen result, true) ∧
    follow (Frame := Frame) .watching [.removed, .online] = (.detached, false) :=
  ⟨rfl, rfl⟩

end V2.Client.WebMount

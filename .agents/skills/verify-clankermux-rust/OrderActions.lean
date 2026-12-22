import ExitDelivery
import V2.Summary

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication Publication.Trace ExitBatch ExitSchedule V2.ExitOrder
open V2.Publication (publications Numbered)
open V2.Summary (Candidate Observation select finalFields)

namespace ExitChoice

inductive Kind where
  | created | changed | exited
  deriving DecidableEq

def Kind.event : Kind → ExitBatch.Snapshot → ExitBatch.Event
  | .created => .SessionCreated
  | .changed => .SessionChanged
  | .exited => .SessionExited

structure Choice where
  map : Map
  kind : Kind
  source : Candidate
  raw : ExitBatch.Snapshot
  sent : ExitBatch.Snapshot

inductive Action where
  | page (source : Candidate) (row : ExitBatch.Snapshot)
  | event (map : Map) (e : ExitBatch.Event)
  | summary (choice : Choice)

def Action.raw : Action → Option Publication.Trace.Offer
  | .page .. => none
  | .event m e => some (m, e)
  | .summary c => some (c.map, c.kind.event c.raw)

def Action.sent : Action → Option Publication.Trace.Offer
  | .page .. => none
  | .event m e => some (m, e)
  | .summary c => some (c.map, c.kind.event c.sent)

def Action.request : Action → Option Candidate
  | .page c _ => some c
  | .event .. => none
  | .summary c => some c.source

def Action.row : Action → Option Observation
  | .page c s => some ⟨c.cut, true, Pages.project s⟩
  | .event .. => none
  | .summary c => some ⟨c.source.cut, false, Pages.project c.sent⟩

def raw (xs : List Action) := xs.filterMap Action.raw
def sent (xs : List Action) := xs.filterMap Action.sent
def requests (xs : List Action) := xs.filterMap Action.request
def rows (xs : List Action) := xs.filterMap Action.row
def latest (start : Nat) (xs : List Action) :=
  (requests xs).foldl (fun previous c => max previous c.capture) start

def Other (id : String) (m : Map) (e : ExitBatch.Event) : Prop :=
  ∀ s, e = .SessionCreated s ∨ e = .SessionExited s ∨ (e = .SessionChanged s ∧ visible m id) → s.id ≠ id

structure Selected (id : String) (history : Nat → V2.Session) (finish : Nat) (xs : List Action) : Prop where
  chosen : rows xs = select history 0 (requests xs)
  ready : V2.Summary.Available 0 (requests xs)
  source : ∀ c, .summary c ∈ xs → Pages.project c.raw = (history c.source.capture).view false
  exit : ∀ c, .summary c ∈ xs → c.kind = .exited → c.source.capture = finish
  others : ∀ m e, .event m e ∈ xs → Other id m e
  key : ∀ i, (history i).id = id

end ExitChoice

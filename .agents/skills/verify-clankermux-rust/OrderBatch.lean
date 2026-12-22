import OrderState
import SummaryDrainProof

open Aeneas Aeneas.Std Result OrderState OrderLedger
open SummaryDrain summary_drain

namespace OrderBatch

structure Batch where
  session : Session
  tail : Option DrainEvent

def Batch.queued (b : Batch) := b.session.events.val.map event
def Batch.direct (b : Batch) := b.tail.map event
def Batch.size (b : Batch) := count b.queued b.direct

def Batch.inputs (b : Batch) := b.queued.filter queuedSummary ++ b.direct.toList

def raw (src : Source) (p : Nat) := (src.kind p).event (src.row (src.stamp p))

structure Capture (src : Source) (st : State) (b : Batch) (cut : Nat) : Prop where
  counter : b.session.issued.val = st.issued
  room : st.issued + b.size ≤ Std.U64.max
  samples : b.inputs = (List.range' (st.issued + 1) b.size).map (raw src)
  later : st.now ≤ cut
  locked : src.At cut (st.issued + b.size)

def start : Registry := ⟨⟨[], 0⟩⟩

def issued (out : Registry) := (log out).filterMap summary

def finish (st : State) (cut : Nat) (after : Session) (out : Registry) : State :=
  ⟨cut, after.issued.val, (issued out).map (·.2.1) :: st.pending, st.slots⟩

def Release (src : Source) (b : Batch) (after : Session) (out : Registry) :=
  ∃ d, b.session.drain src.handle b.tail = ok (d, after) ∧ d.publish start = ok out

theorem capture {src st b cut} (held : Capture src st b cut) :
    ∃ after out, Release src b after out ∧ after.events.val = [] ∧
      after.issued.val = st.issued + b.size ∧
      (issued out).map Prod.fst = List.replicate b.size src.handle.val ∧
      (issued out).map (·.2.1) = List.range' (st.issued + 1) b.size ∧
      (issued out).map (·.2.2) = (List.range' (st.issued + 1) b.size).map (raw src) := by
  have room := held.room
  rw [← held.counter] at room
  obtain ⟨d, after, out, call, sent, _, stop, cleared, trace⟩ :=
    SummaryDrain.offer b.session src.handle b.tail start room
  have numbered := positions src.handle.val st.issued b.queued b.direct
  dsimp only at numbered
  refine ⟨after, out, ⟨d, call, sent⟩, cleared, ?_, ?_⟩
  · rw [stop, held.counter]; rfl
  · simp only [issued, trace, held.counter, show log start = [] from rfl, List.nil_append]
    exact ⟨numbered.1, numbered.2.1, numbered.2.2.trans held.samples⟩

theorem allocated {src st b cut after out used high prior} (valid : Valid src st used high prior)
    (held : Capture src st b cut) (released : Release src b after out) :
    Valid src (finish st cut after out) used high prior := by
  obtain ⟨a, r, ⟨d, call, sent⟩, _, stop, _, positions, _⟩ := capture held
  obtain ⟨d', call', sent'⟩ := released
  cases ok_injective (call.symm.trans call')
  cases ok_injective (sent.symm.trans sent')
  unfold finish
  rw [stop, positions]
  exact valid.grant cut b.size held.later held.locked

theorem callback {T : Type} (f : core.ops.function.FnOnce T Registry Registry) (cb : T)
    (preserve : ∀ r, ∃ t, f.call_once cb r = ok t ∧ issued t = issued r)
    (d : Drain) (out : Registry) (alone : d.publish start = ok out)
    (room : d.before.val + count (d.events.val.map event) (d.tail.map event) ≤ Std.U64.max) :
    ∃ t, d.publish_with f start cb = ok t ∧ issued t = issued out := by
  obtain ⟨q, queued, done⟩ := publishWith f cb d start room
  obtain ⟨r, call, same⟩ := preserve q
  obtain ⟨t, run, logged⟩ := done r call
  obtain ⟨u, bare, trace⟩ := publish d start room
  cases ok_injective (bare.symm.trans alone)
  refine ⟨t, run, ?_⟩
  unfold issued at same ⊢
  rw [logged, trace, ← queued, List.filterMap_append, List.filterMap_append, same]

end OrderBatch

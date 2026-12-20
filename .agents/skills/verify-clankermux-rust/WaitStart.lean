import WaitRun

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

structure Start (lock : Lock) (s : V2.StreamSource.State) (ring markers : Nat) : Prop where
  existsStream : ∃ events, V2.StreamSource.run V2.StreamSource.start events = some s
  live : ∃ l, Represents lock.session l s ring markers
  size : UScalar.inBounds .U64 s.history.bytes.length

private theorem Start.cursor {lock s ring markers} (initial : Start lock s ring markers) :
    ∃ pos, lock.session.cursor = ok pos ∧ cursor pos = s.history.cursor := by
  obtain ⟨l,body,_,_,c,n,xs,ms,reach,eq,_,_⟩ := initial.live
  have size := initial.size
  rw [← eq] at size ⊢
  simp only [history,List.length_map] at size
  exact liveCursor reach size lock.session l body rfl

def Runs (owner : Binding) (s : V2.StreamSource.State) (ring markers : Nat)
    (matcher : V2.Wait.Matcher) (v : V2.Wait.Arm) (w : Waiter) : Prop :=
  ∀ (ceiling : Nat) (timeout : Option Std.U64) (leg : Leg) (rest : List Leg),
    V2.Wait.Continuous ring markers s ((leg :: rest).map Leg.cut) →
    (∀ l ∈ leg :: rest, l.Align owner ring markers ∧ Timed ceiling v timeout l) →
    ∀ result, execute owner.wake timeout (shiftOrigin w (leg.cut.sample.nowNs - v.startedNs))
      (leg :: rest) = ok (some result) ↔
      V2.Wait.run ring markers ceiling matcher v (timeout.map UScalar.val)
        ((leg :: rest).map Leg.cut) result

private theorem Active.runs {owner s ring markers matcher compile v w}
    (active : Active compile matcher v v.startedNs w (V2.Wait.initial v.after.offset))
    (start : V2.Wait.Starts v s) : Runs owner s ring markers matcher v w :=
  fun _ _ leg rest trace align _ => continuous leg rest start trace align active

theorem waitRun {lock s ring markers compile matcher f facts after}
    (start : Start lock s ring markers)
    (valid : represents compile f facts) (supported : Supported compile matcher f)
    (p : Option CursorParams) (now : Nat)
    (accepted : V2.Wait.anchor s.history.cursor (p.map requested) = .ok after) :
    ∃ pos w, plain.decision.anchor lock.session p = ok (.Ok pos) ∧ cursor pos = after ∧
      Waiter.new f pos = ok w ∧
      Runs lock.binding s ring markers matcher (V2.Wait.arm facts after now) w := by
  obtain ⟨current,read,equal⟩ := start.cursor
  obtain ⟨ans,call,agree⟩ := anchor read p
  rw [equal,accepted] at agree
  rcases ans with pos|⟨e,msg⟩
  · change cursor pos = after at agree
    subst after
    obtain ⟨w,init,active⟩ := activeWait valid supported pos now
    exact ⟨pos,w,call,rfl,init,active.runs ⟨start.existsStream,((V2.Wait.anchorBound ..).mp accepted).2⟩⟩
  · cases e <;> contradiction

theorem sendRun {lock s ring markers compile matcher f facts}
    (start : Start lock s ring markers)
    (valid : represents compile f facts) (supported : Supported compile matcher f) (now : Nat) :
    ∃ w, Waiter.for_send f lock.session = ok w ∧
      Runs lock.binding s ring markers matcher
        (V2.Wait.forSend facts s.history.cursor lock.session.records.tick.val now) w := by
  obtain ⟨pos,read,equal⟩ := start.cursor
  obtain ⟨w,init,active⟩ := activeSend valid supported read now
  have offset : pos.offset.val = s.history.cursor.offset := congrArg V2.Cursor.offset equal
  rw [equal,offset] at active
  exact ⟨w,init,active.runs ⟨start.existsStream,Nat.le_refl _,Nat.le_refl _⟩⟩

end Wait

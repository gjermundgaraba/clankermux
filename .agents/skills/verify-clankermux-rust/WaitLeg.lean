import V2.WaitGrowth
import OutputTurn

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (history cursor)

namespace Wait

structure Binding where
  server : Nat
  allocation : Nat
  id : String
  wake : Nat

structure Lock where
  server : Nat
  allocation : Nat
  session : Session

def Lock.binding (l : Lock) : Binding := ⟨l.server, l.allocation, l.session.id, l.session.wake⟩

structure Leg where
  cut : V2.Wait.Cut
  read : Lock
  locked : Lock

def Represents (s : Session) (l : Live) (state : V2.StreamSource.State)
    (ring markers : Nat) : Prop :=
  s.body = .Live l ∧ s.exited_at.isSome = state.exit.isSome ∧ s.exit.map StreamProof.exit = state.exit ∧
  ∃ c n xs ms, Reachable c n xs ms l.stream ∧
    history xs ms = state.history ∧ c.val = ring ∧ n.val = markers

structure Leg.Align (owner : Binding) (ring markers : Nat) (leg : Leg) : Prop where
  same : leg.read.binding = owner ∧ leg.locked.binding = owner
  removal : leg.read.session.removed → leg.locked.session.removed
  key : Keyed leg.read.session.records
  space : leg.cut.seen.history.bytes.length + ring < Std.Usize.max
  size : UScalar.inBounds .U64 leg.cut.seen.history.bytes.length
  observe : ∃ l, Represents leg.read.session l leg.cut.seen ring markers ∧
    0 ≤ (leg.cut.sample.nowNs : Int) + l.last_output ∧
    ∀ pos, cursor pos = leg.cut.seen.history.cursor →
      leg.cut.sample = sample leg.read.session pos (some l) leg.cut.sample.nowNs
        (prompts (some l) (V2.Wait.markerAt leg.cut.seen.history ring markers))
  removed : leg.cut.removed = leg.locked.session.removed
  relock : ∃ l, Represents leg.locked.session l leg.cut.locked ring markers

theorem Leg.Align.sameHandle {owner ring markers a b}
    (first : Leg.Align owner ring markers a) (last : Leg.Align owner ring markers b) :
    a.read.server = b.locked.server ∧ a.read.allocation = b.locked.allocation ∧
      a.read.session.id = b.locked.session.id ∧ a.read.session.wake = b.locked.session.wake := by
  have equal := first.same.1.trans last.same.2.symm
  simpa only [Lock.binding, Binding.mk.injEq] using equal

private theorem Leg.Align.lock {owner ring markers leg}
    (align : Leg.Align owner ring markers leg) :
    Relocked leg.locked.session (leg.cut.round ring markers).marker := by
  intro _
  obtain ⟨l,body,_,_,c,n,xs,ms,reached,seen,hc,hn⟩ := align.relock
  exact ⟨l,c,n,xs,ms,body,reached,by simp [V2.Wait.Cut.round,seen,hc,hn]⟩

def Supported (compile : Compiler) (matcher : V2.Wait.Matcher) (f : Facts) : Prop :=
  match f.output with
  | some (.Text needle) => 0 < needle.val.length ∧ needle.val.length ≤ 131073
  | some (.Regex regex) =>
    ValidMatcher regex ∧ (∀ p : String, compile p.toUTF8.data.toList = some regex →
      matcher p = fun bs n => (regex bs n).map endpoints)
  | none => False

def Uses (w : Waiter) (before : V2.Wait.Window) : Prop :=
  match w.facts.output with
  | some (.Text needle) => tracks ⟨w.scanned,w.plain⟩ needle.val before
  | some (.Regex _) =>
    Writer w.plain before.offsets w.scanned ∧ view ⟨w.scanned,w.plain⟩ before.offsets = before
  | none => False

structure Active (compile : Compiler) (matcher : V2.Wait.Matcher) (v : V2.Wait.Arm)
    (now : Nat) (w : Waiter) (before : V2.Wait.Window) : Prop where
  armed : armedLike compile now w v
  time : 0 ≤ (now : Int) + w.started
  supported : Supported compile matcher w.facts
  uses : Uses w before

theorem Active.shifted {compile matcher v now w before} (current : Active compile matcher v now w before)
    {later : Nat} (time : now ≤ later) :
    Active compile matcher v later (shiftOrigin w (later-now)) before := by
  have shifted := sameClock current.armed (later-now)
  rw [Nat.add_sub_of_le time] at shifted
  refine ⟨shifted,?_,current.supported,current.uses⟩
  have := current.time
  simp only [shiftOrigin,Int.ofNat_sub time]
  omega

private theorem stored {p xs scanned} (stored : Writer p xs scanned) : p.bytes.val.length ≤ scanned.val := by
  rw [stored.size]
  suffices ∀ ys : List Nat, ∀ floor, ys.Pairwise (· < ·) → (∀ x ∈ ys, x < scanned.val) →
      (∀ x ∈ ys, floor ≤ x) → floor ≤ scanned.val → floor + ys.length ≤ scanned.val by
    simpa using this xs 0 stored.increasing stored.bounded (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
  intro ys
  induction ys with
  | nil => simp
  | cons x xs ih =>
    intro floor ordered high low _
    have ⟨all,rest⟩ := List.pairwise_cons.mp ordered
    have hi := high x (by simp)
    have lo := low x (by simp)
    have size := ih (x+1) rest (fun y mem => high y (by simp [mem])) all hi
    simp only [List.length_cons]
    omega

private theorem Active.aligned {compile matcher v now w before} (act : Active compile matcher v now w before) :
    before.scanned = w.scanned.val ∧ w.plain.bytes.val.length ≤ w.scanned.val := by
  have used := act.uses
  unfold Uses at used
  split at used
  · obtain ⟨_,_,_,pending,rfl⟩ := used
    exact ⟨rfl, stored pending.writer⟩
  · obtain ⟨writer,eq⟩ := used
    exact ⟨congrArg V2.Wait.Window.scanned eq.symm,stored writer⟩
  · contradiction

private theorem Turn.advance {w s after v now timeout before state source matcher marker kept compile}
    (turn : Turn w s after v now timeout before state source matcher marker kept)
    (active : Active compile matcher v now w before)
    (keep : ∀ next window, SameArm w next → kept next window → Uses next window) :
    Turn w s after v now timeout before state source matcher marker (Active compile matcher v now) := by
  obtain ⟨pass,answer,next,read,resolve,same,law⟩ := turn
  refine ⟨pass,answer,next,read,resolve,same,?_⟩
  intro stop notified
  have ⟨answer,keep'⟩ := law stop notified
  exact ⟨answer,fun due h => ⟨same.preserves active.armed,by rw [same.2.1]; exact active.time,
    by rw [same.1]; exact active.supported,keep _ _ same (keep' due h)⟩⟩

theorem Leg.Align.check {owner ring markers leg compile matcher v w before}
    (align : Leg.Align owner ring markers leg)
    (active : Active compile matcher v leg.cut.sample.nowNs w before)
    (current : before.scanned ≤ leg.cut.seen.history.bytes.length) (timeout : Option Std.U64) :
    let r := leg.cut.round ring markers
    Turn w leg.read.session leg.locked.session v leg.cut.sample.nowNs timeout before r.sample r.live
      matcher r.marker (Active compile matcher v leg.cut.sample.nowNs) := by
  obtain ⟨l,⟨body,_,_,c,n,xs,ms,reach,observed,hc,hn⟩,_,project⟩ := align.observe
  have fit := align.size
  have room := align.space
  rw [← observed,← hc] at room
  rw [← observed] at fit current
  simp only [history,List.length_map] at fit current room
  have ⟨eq,len⟩ := active.aligned
  have used := active.uses
  have support := active.supported
  unfold Supported at support
  unfold Uses at used
  split at used
  · rename_i needle output
    rw [output] at support
    obtain ⟨positive,limit⟩ := support
    obtain ⟨pos,read,checked⟩ := literalTurn active.armed active.time align.key body reach fit timeout
      (by omega) (by omega) output positive limit used align.lock matcher
    rw [observed,hc,hn,← project pos (read.trans (congrArg V2.History.cursor observed))] at checked
    exact checked.advance active (by
      intro next window same pending
      simp only [Uses,same.1,output]
      exact pending)
  · rename_i f output
    rw [output] at support
    obtain ⟨sound,agrees⟩ := support
    obtain ⟨writer,window⟩ := used
    obtain ⟨pattern,pos,_,compiled,read,law⟩ := regexTurn active.armed active.time align.key body reach
      fit timeout (by omega) (by omega) output sound writer align.lock
    have checked := law matcher (agrees _ compiled)
    rw [window,observed,hc,hn,← project pos (read.trans (congrArg V2.History.cursor observed))] at checked
    exact checked.advance active (by
      intro next window same pending
      simp only [Uses,same.1,output]
      exact pending)
  · contradiction

theorem Leg.Align.alreadyRemoved {owner ring markers leg compile matcher v w before}
    (align : Leg.Align owner ring markers leg)
    (active : Active compile matcher v leg.cut.sample.nowNs w before)
    (current : before.scanned ≤ leg.cut.seen.history.bytes.length) (timeout : Option Std.U64)
    (gone : leg.read.session.removed) :
    ∃ pass next msg,
      w.observe leg.read.session (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass ∧
      w.resolve leg.locked.session pass = ok (.Err (.NoSuchSession, msg), next) :=
  (align.check active current timeout).removed (align.removal gone)

end Wait

import Relock

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

def Relocked (s : Session) (marker : Nat → Nat) : Prop :=
  s.removed = false → ∃ l c n xs ms, s.body = .Live l ∧ Reachable c n xs ms l.stream ∧
    marker = V2.Wait.markerAt (history xs ms) c.val n.val

def SameArm (w next : Waiter) : Prop :=
  next.facts = w.facts ∧ next.started = w.started ∧ next.after = w.after ∧ next.status_since = w.status_since

theorem SameArm.preserves {w next : Waiter} (same : SameArm w next) {compile now v}
    (armed : armedLike compile now w v) : armedLike compile now next v := by
  simpa only [armedLike, same.1, same.2.1, same.2.2.1, same.2.2.2] using armed

def Turn (w : Waiter) (s after : Session) (v : V2.Wait.Arm) (now : Nat) (timeout : Option Std.U64)
    (before : V2.Wait.Window) (sample : V2.Wait.Sample) (source : Source)
    (matcher : V2.Wait.Matcher) (marker : Nat → Nat) (kept : Waiter → V2.Wait.Window → Prop) : Prop :=
  ∃ pass answer next,
    w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass ∧
    w.resolve after pass = ok (answer, next) ∧
    SameArm w next ∧
    ∀ stop notified,
      let result := V2.Wait.turn matcher v (timeout.map UScalar.val) before
        ⟨sample, source, after.removed, marker, stop, notified⟩
      outcome s.wake now answer = some result.2 ∧
      ∀ due, result.2 = .pending due → kept next result.1

private theorem acquire {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (ready : armedLike compile now w v) (time : 0 ≤ (now : Int) + w.started)
    {s : Session} (key : Keyed s.records) {l : Live} (body : s.body = .Live l)
    {c n xs ms} (r : Reachable c n xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (timeout : Option Std.U64)
    (before : V2.Wait.Window) (aligned : before.scanned = w.scanned.val)
    (current : w.scanned.val ≤ xs.length) {needle} (enabled : v.facts.output = some needle) :
    ∃ pos pass start bytes, cursor pos = (history xs ms).cursor ∧
      w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass ∧
      pass.output = some (start,bytes) ∧
      let observed := V2.Wait.observe v before
        (sample s pos (some l) now (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val n.val)))
        (some (history xs ms,c.val)) (timeout.map UScalar.val)
      observed.chunk = some (chunk start bytes) ∧ outcome s.wake now pass.fallback = some observed.fallback ∧
      xs.length = start.val + bytes.val.length ∧ bytes.val.length ≤ c.val := by
  obtain ⟨pos,eq,pass,read,input,fallback⟩ := liveObserve ready time key body r fits timeout []
  simp only [V2.Wait.observe, enabled, view, history, V2.Wait.unscanned, List.length_map,
    Nat.not_lt.mpr current, ↓reduceIte] at input
  cases out : pass.output with
  | none => simp [out] at input
  | some pair =>
    obtain ⟨start,bytes⟩ := pair
    rw [out, Option.map_some] at input
    refine ⟨pos,pass,start,bytes,eq,read,out,?_,fallback,?_⟩
    · simpa only [V2.Wait.observe, enabled, aligned, history, V2.Wait.unscanned, List.length_map,
        Nat.not_lt.mpr current, ↓reduceIte] using input.symm
    · simp only [Option.some.injEq, chunk, V2.Wait.Chunk.mk.injEq] at input
      have len := congrArg List.length input.2
      simp only [List.length_map, List.length_drop] at len
      omega

private def Delivers (w : Waiter) (pass : Observation) (after : Session) (wake now : Nat)
    (kept : Waiter → V2.Wait.Window → Prop) (expected : V2.Wait.Pass)
    (marker : Nat → Nat) (result : V2.Wait.Window × Option (Nat × Nat)) : Prop :=
  let checked := V2.Wait.resolve expected result.1 result.2 after.removed marker
  ∃ answer next, w.resolve after pass = ok (answer, next) ∧
    SameArm w next ∧
    outcome wake now answer = some checked ∧
    ∀ due, checked = .pending due → kept next result.1

private theorem deliverMiss {w : Waiter} {pass : Observation} {after wake now kept expected marker window}
    {next : plain.Search} (done : (search w).scan pass.output = ok (none, next))
    (fallback : outcome wake now pass.fallback = some (V2.Wait.Pass.fallback expected))
    (tracked : kept (update w next) window) :
    Delivers w pass after wake now kept expected marker (window, none) := by
  cases gone : after.removed with
  | true =>
    obtain ⟨msg,call⟩ := removed gone done
    exact ⟨_,_,call,⟨rfl,rfl,rfl,rfl⟩,by simp [V2.Wait.resolve,gone,outcome],by simp [V2.Wait.resolve,gone]⟩
  | false =>
    exact ⟨_,_,miss gone done,⟨rfl,rfl,rfl,rfl⟩,by simpa [V2.Wait.resolve,gone] using fallback,fun _ _ => tracked⟩

private theorem deliverHit {w : Waiter} {pass : Observation} {after wake now kept expected marker}
    (relock : Relocked after marker) {next : plain.Search} {i j : Std.Usize}
    (done : (search w).scan pass.output = ok (some (i,j), next))
    (ordered : i.val ≤ j.val) (fits : j.val ≤ next.plain.bytes.val.length)
    {a b : Std.U64} (range : (positions next).resolve i j = ok (a,b))
    {window : V2.Wait.Window} {lo hi : Nat} (coords : (a.val,b.val) = V2.Wait.locate window lo hi)
    (slice : ((next.plain.bytes.val.map byte).drop i.val).take (j.val-i.val) =
      (window.bytes.drop lo).take (hi-lo)) :
    Delivers w pass after wake now kept expected marker (window, some (lo,hi)) := by
  cases gone : after.removed with
  | true =>
    obtain ⟨msg,call⟩ := removed gone done
    exact ⟨_,_,call,⟨rfl,rfl,rfl,rfl⟩,by simp [V2.Wait.resolve,gone,outcome],by simp [V2.Wait.resolve,gone]⟩
  | false =>
    obtain ⟨l,c,n,xs,ms,body,r,rfl⟩ := relock gone
    obtain ⟨pos,lookup,eq⟩ := livePosition r after l body rfl b
    obtain ⟨text,convert,bytes⟩ := textSlice next.plain.bytes i j ordered fits
    rw [slice] at bytes
    simp only [Delivers, gone, V2.Wait.wins, hit gone done, range, convert, bind_ok]
    simp [lookup, V2.Wait.matchAt, ← coords, eq, bytes, outcome]
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem completes {w : Waiter} {s after v now} {timeout : Option Std.U64} {before observed source matcher marker kept}
    {pass : Observation} (read : w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass)
    (delivered :
      let expected := V2.Wait.observe v before observed source (timeout.map UScalar.val)
      Delivers w pass after s.wake now kept expected marker (V2.Wait.scan matcher before v.facts.output expected.chunk)) :
    Turn w s after v now timeout before observed source matcher marker kept := by
  obtain ⟨ans,next,resolve,arm,agreement,keep⟩ := delivered
  exact ⟨pass,ans,next,read,resolve,arm,fun _ _ => ⟨agreement,keep⟩⟩

theorem literalTurn {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (ready : armedLike compile now w v) (time : 0 ≤ (now : Int) + w.started)
    {s : Session} (key : Keyed s.records) {l : Live} (body : s.body = .Live l)
    {c n xs ms} (r : Reachable c n xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (timeout : Option Std.U64)
    (current : w.scanned.val ≤ xs.length) (room : w.plain.bytes.val.length + c.val < Std.Usize.max)
    {needle : alloc.vec.Vec Std.U8} (enabled : w.facts.output = some (.Text needle))
    (positive : 0 < needle.val.length) (limit : needle.val.length ≤ 131073)
    {before} (tracked : tracks ⟨w.scanned,w.plain⟩ needle.val before)
    {after marker} (relock : Relocked after marker) (matcher : V2.Wait.Matcher) :
    ∃ pos, cursor pos = (history xs ms).cursor ∧ Turn w s after v now timeout before
      (sample s pos (some l) now (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val n.val)))
      (some (history xs ms,c.val)) matcher marker (fun q => tracks ⟨q.scanned,q.plain⟩ needle.val) := by
  have output : v.facts.output = some (.literal (needle.val.map byte)) := by
    have pair := ready.1.2.2.2.2
    rw [enabled] at pair
    rcases h : v.facts.output with _|(_|_) <;> simp_all
  have aligned : before.scanned = w.scanned.val := by obtain ⟨_,_,_,_,rfl⟩ := tracked; rfl
  obtain ⟨pos,pass,start,bytes,eq,read,input,observed,fallback,total,len⟩ :=
    acquire ready time key body r fits timeout before aligned current output
  obtain ⟨found,q,call,contract⟩ := searchLiteral needle positive limit tracked start bytes
    (UScalar.ofNatCore xs.length fits) (by simpa using total) (by dsimp only; omega)
  have done : (search w).scan pass.output = ok (found,armed q (.Text needle)) := by
    simpa only [search, input, enabled, armed] using call
  let expected := V2.Wait.observe v before
    (sample s pos (some l) now (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val n.val)))
    (some (history xs ms,c.val)) (timeout.map UScalar.val)
  refine ⟨pos,eq,completes read ?_⟩
  change Delivers _ _ _ _ _ _ expected _ (V2.Wait.scan matcher before v.facts.output expected.chunk)
  have seen : expected.chunk = some (chunk start bytes) := observed
  rw [output, seen]
  simp only [V2.Wait.scan, Option.getD_some, List.length_map]
  rcases found with _|⟨i,j⟩
  · obtain ⟨failed,old⟩ := contract
    rw [failed, Option.map_none]
    exact deliverMiss done fallback old
  · obtain ⟨d,a,b,success,stop,range,_,window,coords⟩ := contract
    have prefixBound := (V2.Wait.earliest success).1.length_le
    simp only [List.length_map,List.length_drop] at prefixBound
    have projected := congrArg V2.Wait.Window.bytes window
    simp only [view] at projected
    have size := congrArg List.length projected
    simp only [List.length_map, List.length_drop] at size
    rw [success,Option.map_some,Nat.add_assoc,← stop]
    refine deliverHit relock done (by omega) (by simp only [armed]; omega) range coords ?_
    simp only [armed, projected, List.drop_drop, Nat.add_sub_add_left]

def ValidMatcher (f : regex.regex.bytes.Regex) : Prop :=
  ∀ bs n i j, f bs n = some (i,j) → i.val ≤ j.val ∧ j.val ≤ bs.length

theorem regexTurn {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (ready : armedLike compile now w v) (time : 0 ≤ (now : Int) + w.started)
    {s : Session} (key : Keyed s.records) {l : Live} (body : s.body = .Live l)
    {c n xs ms} (r : Reachable c n xs ms l.stream)
    (fits : UScalar.inBounds .U64 xs.length) (timeout : Option Std.U64)
    (current : w.scanned.val ≤ xs.length) (room : w.plain.bytes.val.length + c.val ≤ Std.Usize.max)
    {f : regex.regex.bytes.Regex} (enabled : w.facts.output = some (.Regex f))
    (sound : ValidMatcher f) {raw} (valid : Writer w.plain raw w.scanned)
    {after marker} (relock : Relocked after marker) :
    ∃ pattern pos, v.facts.output = some (.regex pattern) ∧ compile pattern.toUTF8.data.toList = some f ∧
      cursor pos = (history xs ms).cursor ∧
      ∀ matcher : V2.Wait.Matcher, matcher pattern = (fun bs n => (f bs n).map endpoints) →
        Turn w s after v now timeout (view ⟨w.scanned,w.plain⟩ raw)
          (sample s pos (some l) now (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val n.val)))
          (some (history xs ms,c.val)) matcher marker
          (fun q window => Writer q.plain window.offsets q.scanned ∧ view ⟨q.scanned,q.plain⟩ window.offsets = window) := by
  obtain ⟨pattern,output,compiled⟩ : ∃ p, v.facts.output = some (.regex p) ∧ compile p.toUTF8.data.toList = some f := by
    have pair := ready.1.2.2.2.2
    rw [enabled] at pair
    rcases h : v.facts.output with _|(_|_) <;> simp_all
  let before := view ⟨w.scanned,w.plain⟩ raw
  obtain ⟨pos,pass,start,bytes,eq,read,input,observed,fallback,total,len⟩ :=
    acquire ready time key body r fits timeout before rfl current output
  obtain ⟨found,q,ys,call,matchEq,writer,project⟩ := regexStep f (w := ⟨w.scanned,w.plain⟩) valid
    start bytes (by dsimp only; omega) (UScalar.ofNatCore xs.length fits) (by simpa using total)
  have done : (search w).scan pass.output = ok (found,armed q (.Regex f)) := by
    simpa only [search, input, enabled, armed] using call
  refine ⟨pattern,pos,output,compiled,eq,?_⟩
  intro matcher compiledMatcher
  let expected := V2.Wait.observe v before
    (sample s pos (some l) now (prompts (some l) (V2.Wait.markerAt (history xs ms) c.val n.val)))
    (some (history xs ms,c.val)) (timeout.map UScalar.val)
  apply completes read
  change Delivers _ _ _ _ _ _ expected _ (V2.Wait.scan matcher before v.facts.output expected.chunk)
  have seen : expected.chunk = some (chunk start bytes) := observed
  rw [output, seen]
  simp only [V2.Wait.scan, Option.getD_some, compiledMatcher, before, ← matchEq, Option.isNone_map, ← project]
  rcases found with _|⟨i,j⟩
  · exact deliverMiss done fallback ⟨writer,rfl⟩
  · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at project
    unfold V2.Wait.regex at matchEq
    rw [← project] at matchEq
    obtain ⟨⟨i',j'⟩,hit,equal⟩ := Option.map_eq_some_iff.mp matchEq.symm
    have ⟨ordered,bound⟩ := sound _ _ _ _ hit
    simp only [endpoints, Prod.mk.injEq] at equal
    rw [equal.1,equal.2] at ordered
    rw [equal.2] at bound
    obtain ⟨a,b,range,coords⟩ := locate (w := q) writer i j ordered bound
    exact deliverHit relock done ordered (by simpa [armed,view] using bound) range coords rfl

namespace Turn

variable {w : Waiter} {s after : Session} {v : V2.Wait.Arm} {now : Nat}
  {before : V2.Wait.Window} {state : V2.Wait.Sample} {source : Source}
  {matcher : V2.Wait.Matcher} {marker : Nat → Nat} {kept : Waiter → V2.Wait.Window → Prop}

theorem removed {timeout} (checked : Turn w s after v now timeout before state source matcher marker kept)
    (gone : after.removed = true) :
    ∃ pass next msg, w.observe s (afterNs w.started ((timeout.map UScalar.val).map (1000000 * ·))) = ok pass ∧
      w.resolve after pass = ok (.Err (.NoSuchSession, msg), next) := by
  obtain ⟨pass,answer,next,read,resolve,_,law⟩ := checked
  have result := (law 0 false).1
  simp only [V2.Wait.turn, gone, V2.Wait.removed] at result
  unfold outcome at result
  split at result <;> simp_all

def Miss (matcher : V2.Wait.Matcher) (v : V2.Wait.Arm) (before : V2.Wait.Window)
    (state : V2.Wait.Sample) (source : Source) (timeout : Std.U64) :=
  let pass := V2.Wait.observe v before state source (some timeout.val)
  (V2.Wait.scan matcher before v.facts.output pass.chunk).2 = none

theorem expired {timeout : Std.U64} (checked : Turn w s after v now (some timeout) before state source matcher marker kept)
    (alive : after.removed = false) (absent : Miss matcher v before state source timeout)
    {due} (pending : V2.Wait.fallback v state (some timeout.val) = .pending due)
    {stop : Nat} (elapsed : v.startedNs + 1000000 * timeout.val ≤ stop) :
    ∃ pass next, w.observe s (afterNs w.started (some (1000000 * timeout.val))) = ok pass ∧
      (∃ timer, w.resolve after pass = ok (.Ok (.Pending s.wake timer), next) ∧ timer.map (instant now) = due) ∧
      V2.Wait.Ready false stop due ∧
      ∀ later : V2.Wait.Sample, stop ≤ later.nowNs → ∀ recheck,
        V2.Wait.fallback v later (some timeout.val) ≠ .pending recheck := by
  obtain ⟨pass,answer,next,read,resolve,_,law⟩ := checked
  have result := (law stop false).1
  unfold Miss at absent
  simp only [V2.Wait.turn, alive, Option.map_some, absent, V2.Wait.miss] at result
  have ⟨wake, final⟩ := V2.Wait.expiredWhileSearching pending stop elapsed
  refine ⟨pass,next,read,?_,wake,fun later h d => final later d h⟩
  have waiting := result.trans (congrArg some pending)
  unfold outcome at waiting
  split at waiting <;> simp_all

theorem timeout {limit : Std.U64} (checked : Turn w s after v now (some limit) before state source matcher marker kept)
    (alive : after.removed = false) (absent : Miss matcher v before state source limit)
    {pos} (fired : V2.Wait.fallback v state (some limit.val) = .fired .timeout pos) :
    ∃ pass next atPos, w.observe s (afterNs w.started (some (1000000 * limit.val))) = ok pass ∧
      w.resolve after pass = ok (.Ok (.Fired ⟨.Timeout,atPos,none,none,none⟩), next) ∧
      cursor atPos = state.current := by
  obtain ⟨pass,answer,next,read,resolve,_,law⟩ := checked
  have result := (law 0 false).1
  unfold Miss at absent
  simp only [V2.Wait.turn, alive, Option.map_some, absent, V2.Wait.miss] at result
  have noLaterSample := V2.Wait.timeoutCursor fired
  have timed := result.trans (congrArg some fired)
  unfold outcome at timed
  split at timed <;> simp_all

end Turn

end Wait

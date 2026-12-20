import WaitSpawn
open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (history cursor)
namespace Wait.Example

private def atTime (s : stream.Stream) : Session :=
  ⟨"test", none, none, 1, ⟨[],0#u64⟩, false, .Live ⟨s,⟨[],0⟩,0⟩⟩

private def emptyMatch : regex.regex.bytes.Regex := fun _ _ => some (0#usize,0#usize)
private def f : Facts := ⟨false, some (.Regex emptyMatch), none, false, none⟩
private def v : V2.Wait.Facts := ⟨false, some (.regex ""), none, false, none⟩
private def compile : Compiler := fun _ => some emptyMatch

private def startAt : StreamCursor := ⟨0#u64,0#u64⟩
private def hit : Waited := ⟨.Matched,startAt,none,some ⟨"",0#u64⟩,none⟩

private theorem origin {s : stream.Stream} (r : Reachable 2#usize 0#usize [] [] s) :
    (atTime s).cursor = ok startAt := by
  obtain ⟨anchor,call,eq⟩ := liveCursor r (by simp [UScalar.inBounds]) (atTime s) ⟨s,⟨[],0⟩,0⟩ rfl rfl
  have same : anchor = startAt := by
    cases anchor
    exact congrArg₂ StreamCursor.mk (UScalar.eq_of_val_eq (congrArg V2.Cursor.offset eq))
      (UScalar.eq_of_val_eq (congrArg V2.Cursor.marker eq))
  exact call.trans (congrArg ok same)

private theorem matchedAnswer {wake now ans} {pos : StreamCursor} {off : Std.U64} {text : String}
    (actual : outcome wake now ans = some (.fired (.matched text off.val) (cursor pos))) :
    ans = .Ok (.Fired ⟨.Matched,pos,none,some ⟨text,off⟩,none⟩) := by
  unfold outcome at actual
  split at actual <;> simp [cursor] at actual
  rename_i atPos matched
  cases atPos; cases pos; cases matched
  simp
  exact ⟨UScalar.eq_of_val_eq actual.2.2.1,UScalar.eq_of_val_eq actual.2.2.2,
    actual.1,UScalar.eq_of_val_eq actual.2.1⟩

private def zeroWith (regex : Bool) : Until :=
  ⟨none,some (if regex then ⟨none,some ""⟩ else ⟨some "",none⟩),none,none,none⟩

theorem emptyLiteral (compile : Compiler) :
    ∃ msg, Facts.new invoke (zeroWith false) compile = ok (.Err (.InvalidRequest,msg)) := by
  obtain ⟨out,called,same⟩ := validate compile (zeroWith false)
    (by simp [zeroWith,validInput])
  have rejected : V2.Wait.validate (fun re => (compile re.toUTF8.data.toList).isSome)
      (condition (zeroWith false)) = .error .invalidRequest := rfl
  rw [rejected] at same
  rcases out with _|⟨e,msg⟩
  · contradiction
  · cases e <;> first | contradiction | exact ⟨_,called⟩

private theorem accept :
    Facts.new invoke (zeroWith true) compile = ok (.Ok f) := by
  obtain ⟨out,called,same⟩ := validate compile (zeroWith true) (by simp [zeroWith,validInput])
  have accepted : V2.Wait.validate (fun re => (compile re.toUTF8.data.toList).isSome)
      (condition (zeroWith true)) = .ok v := rfl
  rw [accepted] at same
  rcases out with ⟨x,o,s,p,q⟩|⟨e,msg⟩
  · rcases o with _|(_|_) <;> cases s <;>
      simp [validated,represents,compile,v] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    exact called
  · cases e <;> contradiction

theorem liveZero (p : gate.PendingMap) (id : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max) :
    Facts.new invoke (zeroWith true) compile = ok (.Ok f) ∧
    ∃ s w c after pass next msg gone,
      stream.Stream.new 2#usize 0#usize = ok s ∧
      (atTime s).cursor = ok startAt ∧ Waiter.for_send f (atTime s) = ok w ∧
      Spawned p id stop w (some 0#u64) startAt c after ∧
      w.observe (atTime s) (some 0) = ok pass ∧
      w.resolve (atTime s) pass = ok (.Ok (.Fired hit),next) ∧
      Replied id startAt c after hit ∧
      w.resolve {atTime s with removed := true} pass = ok (.Err (.NoSuchSession,msg),gone) := by
  refine ⟨accept,?_⟩
  obtain ⟨s,_,_,_,new,_⟩ := readWitness
  have reach := Reachable.start new
  let marker := V2.Wait.markerAt (history [] []) 2 0
  let ses := atTime s
  let live : Live := ⟨s,⟨[],0⟩,0⟩
  have relock : Relocked ses marker := fun _ => ⟨live,2#usize,0#usize,[],[],rfl,reach,rfl⟩
  have key : Keyed ses.records := by simp [Keyed, ProgramProof.Keyed, asTable, ses, atTime]
  have valid : represents compile f v := by simp [represents, compile, f, v]
  have readCursor := origin reach
  obtain ⟨w,init,⟨facts,_,_,started,scanned,_,writer,empty⟩,ready⟩ := forSend valid readCursor 0
  obtain ⟨c,after,launched,reply⟩ := spawn p id stop w (some 0#u64) startAt room
  have sound : ValidMatcher emptyMatch := by simp [ValidMatcher,emptyMatch]
  have openTurn := fun {t : Session} (rel : Relocked t marker) => regexTurn ready (by simp [started]) key (l := live) rfl reach
    (by simp [UScalar.inBounds]) (some 0#u64) (by simp [scanned,startAt]) (by simp [writer.size]; scalar_tac)
    (show w.facts.output = some (.Regex emptyMatch) by rw [facts];rfl) sound writer rel
  obtain ⟨pattern,pos,_,_,_,law⟩ := openTurn relock
  obtain ⟨pass,ans,next,read,resolve,_,agree⟩ := law (fun _ bs n => (emptyMatch bs n).map endpoints) rfl
  have actual := (agree 0 false).1
  rw [empty] at actual
  change outcome 1 0 ans = some (V2.Wait.matchAt (V2.Wait.initial 0) 0 0 (marker 0)) at actual
  have zero : V2.Wait.matchAt (V2.Wait.initial 0) 0 0 (marker 0) = .fired (.matched "" 0) ⟨0,0⟩ := by
    unfold marker history
    decide +kernel
  rw [zero] at actual
  let lost := {ses with removed := true}
  have removed : Relocked lost marker := by simp [Relocked,lost]
  obtain ⟨_,_,_,_,_,law'⟩ := openTurn removed
  obtain ⟨again,gone,msg,read',fail⟩ := (law' (fun _ bs n => (emptyMatch bs n).map endpoints) rfl).removed rfl
  have same : pass = again := by rw [read,ok.injEq] at read';exact read'
  subst again
  refine ⟨s,w,c,after,pass,next,msg,gone,new,readCursor,init,launched,?_,?_,reply hit,fail⟩
  · simpa [started,afterNs] using read
  · rw [resolve]
    rw [matchedAnswer (pos := startAt) (off := 0#u64) (text := "") actual]; rfl

private def first : V2.Wait.Round :=
  ⟨⟨⟨0,0⟩, [], [], false, none, 0, 0⟩, some (⟨[],[]⟩,2), false, V2.Wait.markerAt ⟨[],[]⟩ 2 0, 1000000, false⟩

private def second : V2.Wait.Round :=
  ⟨⟨⟨2,0⟩, [], [], false, none, 1000001, 1000001⟩, some (⟨[65,66],[]⟩,2), false,
    V2.Wait.markerAt ⟨[65,66],[]⟩ 2 0, 1000001, false⟩

private def model : V2.Wait.Arm :=
  V2.Wait.forSend ⟨false,some (.literal [65,66]),none,false,none⟩ ⟨0,0⟩ 0 0

private def engine : V2.Wait.Matcher := fun _ _ _ => none

private def answer : Waited := ⟨.Matched,⟨2#u64,0#u64⟩,none,some ⟨"AB",0#u64⟩,none⟩
private def textAB : Facts :=
  ⟨false, some (.Text ⟨Slice.from [65#u8,66#u8] (by scalar_tac)⟩), none, false, none⟩

private theorem began :
    V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) first =
      (V2.Wait.initial 0, .pending (some 1000000)) := by decide +kernel

private theorem ended :
    (V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) second).2 =
      .fired (.matched "AB" 0) ⟨2,0⟩ := by decide +kernel

theorem lateTrace :
    V2.Wait.sampledRun 1000001 engine model (some 1) [first,second] (.ok ⟨.matched "AB" 0,⟨2,0⟩⟩) := by
  refine .step ?_ ?_ (by decide +kernel) began ?_ (by decide +kernel) (.last ?_ ?_ (by decide +kernel) ?_)
  · simp [V2.Wait.ConsistentSample,first,V2.Wait.initial,model,V2.Wait.forSend,V2.History.cursor]
  · simp [V2.Wait.Fits,first,model,V2.Wait.forSend,V2.Wait.due]
  · exact .inr ⟨1000000,rfl,by decide +kernel⟩
  · simp [V2.Wait.ConsistentSample,second,V2.Wait.initial,V2.History.cursor]
  · simp [V2.Wait.Fits,second,model,V2.Wait.forSend,V2.Wait.due]
  · rw [ended];rfl

theorem lateSend (p : gate.PendingMap) (id : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max) :
    ∃ s t w c after pass next timer later last,
      stream.Stream.new 2#usize 0#usize = ok s ∧
      Waiter.for_send textAB (atTime s) = ok w ∧
      Spawned p id stop w (some 1#u64) startAt c after ∧
      w.observe (atTime s) (some 1000000) = ok pass ∧
      w.resolve (atTime s) pass = ok (.Ok (.Pending 1 timer),next) ∧ timer.map (instant 0) = some 1000000 ∧
      s.append (Slice.from [65#u8,66#u8] (by scalar_tac)) = ok t ∧
      (shiftOrigin next 1000001).observe (atTime t) (some (-1)) = ok later ∧
      (shiftOrigin next 1000001).resolve (atTime t) later = ok (.Ok (.Fired answer),last) ∧
      Replied id startAt c after answer := by
  obtain ⟨s,t,_,_,new,append,_⟩ := readWitness
  have r := Reachable.start new
  have rt := Reachable.append r append
  let live : Live := ⟨s,⟨[],0⟩,0⟩
  let laterLive : Live := ⟨t,⟨[],0⟩,0⟩
  have key (u) : Keyed (atTime u).records := by simp [Keyed, ProgramProof.Keyed, asTable, atTime]
  have readCursor := origin r
  let needle : alloc.vec.Vec Std.U8 := ⟨Slice.from [65#u8,66#u8] (by scalar_tac)⟩
  obtain ⟨plain,defaultW,start⟩ := trackInitial 0#u64 needle.val (by change 0 < 2;decide)
  let w : Waiter := ⟨textAB,startAt,0#u64,0#u64,plain,0⟩
  have reg : Waiter.for_send textAB (atTime s) = ok w := by
    rw [Waiter.for_send,readCursor]
    simp [bind_ok,Waiter.new,w,defaultW,tokio.time.instant.Instant.now,
      Records.impl.tick,atTime,startAt]
  have valid : armedLike (fun _ => none) 0 w model :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨c,after,enter,reply⟩ := spawn p id stop w (some 1#u64) startAt room
  have small {q : Waiter} (track : tracks ⟨q.scanned,q.plain⟩ needle.val (V2.Wait.initial 0)) :
      q.scanned.val = 0 ∧ q.plain.bytes.val.length = 0 := by
    obtain ⟨h,xs,d,pending,equal⟩ := track
    have z := congrArg V2.Wait.Window.scanned equal
    have nil := congrArg V2.Wait.Window.bytes equal
    simp [V2.Wait.initial] at nil
    exact ⟨z.symm, by simp [pending.bytes,nil]⟩
  have lock : Relocked (atTime s) first.marker := fun _ => ⟨live,2#usize,0#usize,[],[],rfl,r,rfl⟩
  have ready : tracks ⟨w.scanned,w.plain⟩ needle.val (V2.Wait.initial 0) := start
  obtain ⟨pos,eq1,obs,ans,next,read,resolve,arm,law⟩ := literalTurn valid (by simp [w]) (key s)
    (l := live) rfl r (by simp [UScalar.inBounds]) (some 1#u64) (by simp [w])
    (by rw [(small ready).2]; scalar_tac) (needle := needle) rfl (by change 0 < 2;decide) (by change 2 ≤ 131073;decide)
    ready lock engine
  have one := law 1000000 false
  simp only [sample,eq1] at one
  change outcome 1 0 ans = some (V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) first).2 ∧
    ∀ due, (V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) first).2 = .pending due →
      tracks ⟨next.scanned,next.plain⟩ needle.val (V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) first).1 at one
  rw [began] at one
  have kept := one.2 _ rfl
  have ok1 := one.1
  have seen : ∃ timer, ans = .Ok (.Pending 1 timer) ∧ timer.map (instant 0) = some 1000000 := by
    unfold outcome at ok1
    split at ok1 <;> simp_all
  obtain ⟨timer,rfl,due⟩ := seen
  have alive : Relocked (atTime t) second.marker :=
    fun _ => ⟨laterLive,2#usize,0#usize,_,_,rfl,rt,rfl⟩
  have ⟨scanNil,bytesNil⟩ := small kept
  have orig : next.started = 0 := arm.2.1
  have enabled : next.facts.output = some (.Text needle) := by rw [arm.1]; rfl
  have late := sameClock (arm.preserves valid) 1000001
  obtain ⟨_,eq2,check,ans2,last,obs2,res2,_,law2⟩ := literalTurn late
    (by simp [shiftOrigin,orig]) (key t) (l := laterLive) rfl rt (by simp [UScalar.inBounds])
    (some 1#u64) (by simp [shiftOrigin,scanNil]) (by simp [shiftOrigin,bytesNil];scalar_tac)
    enabled (by change 0 < 2;decide) (by change 2 ≤ 131073;decide)
    kept alive engine
  have two := (law2 1000001 false).1
  simp only [sample,eq2] at two
  change outcome 1 1000001 ans2 = some (V2.Wait.turn engine model (some 1) (V2.Wait.initial 0) second).2 at two
  rw [ended] at two
  refine ⟨s,t,w,c,after,obs,next,timer,check,last,new,reg,enter,read,resolve,due,append,?_,?_,reply answer⟩
  · simpa [shiftOrigin,orig,afterNs] using obs2
  · rw [res2]
    rw [matchedAnswer (pos := ⟨2#u64,0#u64⟩) (off := 0#u64) (text := "AB") two]; rfl
end Wait.Example

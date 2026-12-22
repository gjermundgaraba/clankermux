import HeldQueue

open Aeneas Aeneas.Std Result client_step NativeReceive
open V2 (StreamEvent)
open V2.Client (Replay Playable play exits Attempt attempts)

namespace HeldReplay

def ResultAt (m : Replay) (events : List StreamEvent) (stop : V2.Cursor) (qs : List Attempt) :=
  let final := play m qs
  (qs = attempts events ∧ final.failure = none ∧ final.cursor = stop ∧
    final.fired = m.fired ++ events ∧ final.ended = (m.ended || events.any exits)) ∨
  ∃ good seq off cols rows later,
    let rejected := StreamEvent.marker ⟨seq, off, .resized cols rows⟩
    events = good ++ rejected :: later ∧
    qs = attempts good ++ ⟨some rejected, false⟩ :: attempts later ∧
    final.failure = some (.turn .failed) ∧ final.cursor = ⟨off, seq⟩ ∧
    final.fired = m.fired ++ good ∧ final.ended = false ∧
    final.work = (play m (attempts good)).work ++ [.resize cols rows 0 0]

variable {H : Type} (h : Handler H) (d : core.default.Default H) (p : Decode)

private theorem attempt {e f} (matched : HeldPrefix.Matches p f e)
    {s : Attachment H} {m : Replay} {limit mid}
    (clean : m.failure = none) (live : m.ended = false)
    (tracked : V2.track limit m.cursor [e] = some mid) :
    let q := item s (frame f) p
    let step := m.next q
    (q = ⟨some e,true⟩ ∧ step.failure = none ∧ step.cursor = mid ∧
      step.ended = exits e ∧ step.fired = m.fired ++ [e]) ∨
    ∃ seq off cols rows, e = .marker ⟨seq,off,.resized cols rows⟩ ∧
      q = ⟨some e,false⟩ ∧ step.failure = some (.turn .failed) ∧
      step.cursor = ⟨off,seq⟩ ∧ step.ended = false ∧ step.fired = m.fired ∧
      step.work = m.work ++ [.resize cols rows 0 0] := by
  intro q step
  have kind := matched.kind
  have same : q.body = some e := matched.decoded
  cases value : q.resized with
  | true =>
    have eq : q = ⟨some e,true⟩ := by rw [← same, ← value]
    obtain ⟨pos,success⟩ := V2.Client.follows limit m.cursor mid e tracked
    left
    simp [step,eq,Replay.next,clean,live,pos,success]
  | false =>
    have eq : q = ⟨some e,false⟩ := by rw [← same, ← value]
    right
    rcases e with ⟨_,_⟩ | ⟨seq, off, (⟨cols, rows⟩|_)⟩
    · cases state : s.state <;> simp [q,item,reply,state,frame,header,kind,Bootstrap.streamKind,StreamEvent.tag] at value
    · simp [V2.track] at tracked
      refine ⟨seq,off,cols,rows,rfl,eq,?_⟩
      simp [step,eq,Replay.next,clean,live,V2.Client.accept,tracked.1,tracked.2.1]
    · cases state : s.state <;> simp [q,item,reply,state,frame,header,kind,Bootstrap.streamKind,StreamEvent.tag] at value

private theorem bodies {fs es} (paired : List.Forall₂ (HeldPrefix.Matches p) fs es) :
    (fs.map frame).map (fun f => (⟨event f p,true⟩ : Attempt)) = attempts es := by
  induction paired with
  | nil => rfl
  | cons head _ ih =>
    rw [List.map_cons,List.map_cons,ih,head.decoded]
    rfl

private theorem advance (m : Replay) (q : Attempt) (qs : List Attempt) :
    play m (q::qs) = play (m.next q) qs := rfl

theorem outcome {m : Replay} {history : V2.History} {stop limit fs es}
    (paired : List.Forall₂ (HeldPrefix.Matches p) fs es)
    (delivery : history.Delivers limit m.cursor es stop)
    (ready : Playable m.ended (attempts es) es)
    (clean : m.failure = none) {s : Attachment H} {seen qs}
    (run : Attempts h d p s seen (fs.map frame) qs) (fit : m.cursor.marker + fs.length ≤ Std.U64.max)
    {initial : Attachment H} {base} (current : Reflects initial s base seen m) :
    ResultAt m es stop qs := by
  induction paired generalizing s seen qs m with
  | nil =>
    cases run
    have pos := delivery.tracked
    simp [V2.track] at pos
    left
    simp [attempts,play,pos,clean]
  | @cons f e fs es head tail ih =>
    obtain ⟨mid, first, later⟩ := V2.History.Delivers.interrupt (a := [e]) (b := es) delivery
    have live : m.ended = false := by cases eq : m.ended <;> simp [eq] at ready ⊢; cases ready
    rw [live] at ready
    cases ready with
    | read okTail =>
      have trial := attempt p head (s := s) clean live first.tracked
      obtain ⟨r,next,calls,call,reflected,status⟩ :=
        one h d initial s base seen m (frame f) p current clean head.native head.space
          (by simp at fit; omega)
      cases run with
      | pass good rest =>
        rw [good] at call
        cases ok_injective call
        rcases trial with ⟨eq,clear,now,phase,fired⟩ | ⟨_,_,_,_,_,_,bad,_⟩
        · rw [← phase] at okTail
          rw [← now] at later
          have space : (m.next (item s (frame f) p)).cursor.marker + fs.length ≤ Std.U64.max := by
            have := V2.Client.spent m (item s (frame f) p)
            rw [List.length_cons] at fit
            omega
          have restResult := ih later okTail clear rest space reflected
          rcases restResult with ⟨trace,valid,last,sent,ended⟩ |
            ⟨good,seq,off,cols,rows,after,order,trace,failed,last,sent,ended,ops⟩
          · left
            exact ⟨by rw [eq,trace];rfl,valid,last,by rw [advance,sent,fired];simp,
              by rw [advance,ended,phase,live];simp⟩
          · right
            refine ⟨e::good,seq,off,cols,rows,after,by rw [order];rfl,
              by rw [eq,trace];rfl,failed,last,by rw [advance,sent,fired];simp,ended,?_⟩
            rw [advance,ops,eq]
            rfl
        · simp [same,bad] at status
      | stop fail =>
        rw [fail] at call
        cases ok_injective call
        rcases trial with ⟨_,clear,_⟩ | ⟨seq,off,cols,rows,ev,eq,bad,pos,phase,sent,ops⟩
        · simp [same,clear] at status
        · right
          refine ⟨[],seq,off,cols,rows,es,by rw [ev];rfl,?_,?_⟩
          · rw [bodies p tail,eq,ev];rfl
          · rw [advance,V2.Client.stopped _ _ (by rw [bad];simp)]
            exact ⟨bad,pos,by simpa using sent,phase,ops⟩

structure Chunk (reader : Reader H) (before : Terminal H) (chunk : Frame)
    (out : Returned H) (t : Terminal H) : Prop where
  observed : reader.append before (Screen.pushed reader chunk).data = out
  success : out.result = .Ok ()
  owned : out.into = .Ok t
  visible : out.terminal.isSome
  drain : out.drain = .Ok ()
  finished : out.finished

def Drained (current : Attachment H) (seen : Log H) (reader : Reader H)
    (chunk last : Frame) (v : alloc.vec.Vec client.Frame) (n : Std.Usize)
    (out : Returned H) (t : Terminal H) (es : List StreamEvent) (stop : V2.Cursor) :=
  let complete := {current with state := .Bootstrapping out.after (packed v) n}
  current.history h d chunk seen reader =
    ok (.Ok (),complete,seen,(Screen.pushed reader chunk).called .drain) ∧
  ∃ qs r next calls,
    Attempts h d p (transferred complete t) seen (v.val.map frame) qs ∧
    complete.dispatch_held h d last seen p = ok (r,next,calls) ∧
    Reflects complete next seen calls (play (start complete t) qs) ∧
    same r (play (start complete t) qs) ∧ ResultAt (start complete t) es stop qs

open HeldPrefix (Client stage shown view)
open HeldQueue (Stored Overflow cost stored)

def Finish (a : Client H) (dec : HeldPrefix.Decoder H) (before : Terminal H)
    (seen : Log H) (fs : List client.Frame) (es : List StreamEvent) (stop : V2.Cursor)
    (chunk last : Frame) (reader : Reader H) :=
  if cost fs ≤ V2.Client.heldLimit then
    ∃ v n, Stored a dec before fs v n ∧
      ∀ out t, Chunk reader before chunk out t →
        Drained h d p (copy (stored a dec v n) dec v n) seen reader chunk last v n out t es stop
  else Overflow a dec before fs

theorem receive {stream task z history traces events}
    (batch : ResumedBatch.Sent stream task z history traces events)
    (cap : task.max_frame.val ≤ 1048576) (bytes : history.bytes.length ≤ Std.U64.max)
    (a : Client H) (dec : HeldPrefix.Decoder H) (term : Terminal H) (base : Log H)
    (boot : a.state = .Bootstrapping dec (.new _) 0#usize) (visible : dec.terminal = some term)
    (cut : position (copy a dec (.new _) 0#usize) = StreamProof.cursor task.cursor)
    (active : exited (copy a dec (.new _) 0#usize) = false)
    (frames : List client.Frame)
    (delivered : List.Forall₂ (NativeBatch.Received task.channel task.max_frame.val p) traces.val
      (frames.map frame))
    (fit : a.cursor.marker.val + frames.length ≤ Std.U64.max)
    (chunk last : Frame) (snapshot : chunk.header.frame_type = .Snapshot)
    (tag : last.header.frame_type = .SnapshotEnd) (reader : Reader H) :
    ∃ fs es off before seen,
      HeldPrefix.Prepared h d p a dec term base frames events history task.max_frame.val
        (StreamProof.cursor z.cursor) fs es off before seen ∧
      Finish h d p (stage a dec off before) (shown dec before) before seen fs es
        (StreamProof.cursor z.cursor) chunk last reader := by
  obtain ⟨fs,es,off,before,seen,prepared⟩ :=
    HeldPrefix.prepare h d p batch cap bytes a dec term base boot visible cut frames delivered
  refine ⟨fs,es,off,before,seen,prepared,?_⟩
  obtain ⟨front,writes,split,_⟩ := prepared.early
  let startQueue := stage a dec off before
  let decoder := shown dec before
  have accepted := HeldQueue.enqueue startQueue decoder before rfl split.suffix split.queue
  unfold Finish
  split
  · rename_i small
    rw [ite_eq_left small] at accepted
    obtain ⟨v,n,storedFrames⟩ := accepted
    refine ⟨v,n,storedFrames,?_⟩
    intro out t decoded
    let current := copy (stored startQueue decoder v n) decoder v n
    let complete := {current with state := .Bootstrapping out.after (packed v) n}
    have tags : ∀ f ∈ (packed v).val, tagged f ∧ room f p := by
      have all : ∀ f ∈ fs, tagged (frame f) ∧ room (frame f) p := by
        have paired := split.suffix
        clear * - paired
        induction paired with
        | nil => simp
        | cons head _ ih =>
          exact List.forall_mem_cons.mpr ⟨⟨head.native,head.space⟩,ih⟩
      rw [show (packed v).val = fs.map frame by simp [packed,storedFrames.order]]
      intro f mem
      obtain ⟨_,member,rfl⟩ := List.mem_map.mp mem
      exact all _ member
    have space : a.cursor.marker.val + fs.length ≤ Std.U64.max := by
      rw [split.partition,List.length_append] at fit
      omega
    obtain ⟨read,qs,r,next,calls,trace,run,observed,result⟩ :=
      interleaved h d current ⟨decoder.terminal,decoder.drain,decoder.finished,decoder.into⟩
        (packed v) n rfl chunk last snapshot tag seen p reader before rfl out decoded.observed
        decoded.success t decoded.owned decoded.visible decoded.drain decoded.finished tags
        (by simpa [packed,storedFrames.order,current,copy,stored,startQueue,stage] using space)
    have actual : Attempts h d p (transferred complete t) seen (v.val.map frame) qs := by
      have list : (packed v).val = v.val.map frame := by simp [packed]
      rw [list] at trace
      exact trace
    refine ⟨read,qs,r,next,calls,actual,run,observed,result,?_⟩
    rw [storedFrames.order] at actual
    have live : exited complete = false := active
    have initial : Reflects complete (transferred complete t) seen seen (start complete t) := by
      refine ⟨rfl,?_,?_,rfl,rfl,.start⟩ <;> simp [start,transferred,live,phase,operations,ClientReply.visible]
    exact outcome h d p split.suffix prepared.remaining
      (by rw [start,live]; exact prepared.ready) rfl actual space initial
  · rename_i large
    rwa [ite_eq_right large] at accepted

end HeldReplay

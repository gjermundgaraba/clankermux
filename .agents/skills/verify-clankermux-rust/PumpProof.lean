import V2.Pump
import Pump.Funs
import GreetingProof
import ArrivalProof
import TerminateProof
open Aeneas Aeneas.Std Result
namespace PumpProof
open pump V2.Client.Pump

abbrev Response := Decision RoutingError Std.Usize

def named : pump.Error → Cause RoutingError Std.Usize
  | .Protocol e => .protocol (errorView e)
  | .Routed e => .routed e
  | .Closed => .closed
  | .Io e => .io e

def outcome : Step → Response
  | .Stopped => .stopped
  | .Next => .next
  | .End e => .endLoop (named e)

def completed (w : Writer) (q : Queued) := (w.write q.value.val,w.flushed)

theorem writer (w : Writer) (q : Queued) :
    let plan := V2.Client.Pump.write (R := RoutingError) (some true) (some (completed w q))
    ∃ result, pump.write w (some (some q)) true =
      ok (result,{w with log := w.log ++ [some q.value.val] ++ (if plan.2 then [none] else [])}) ∧
      outcome result = plan.1 := by
  dsimp only
  cases write : w.write q.value.val <;> cases flush : w.flushed <;>
    simp [pump.write,send,greeting.Writer.write_all,greeting.Writer.flush,write,flush,greeting.written,
      alloc.vec.Vec.deref,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      core.convert.IntoFrom.into,pump.Error.Insts.CoreConvertFromUsize.from,
      completed,V2.Client.Pump.write,V2.Client.Greeting.transmit,outcome,named]

theorem canceled (w : Writer) (q : Queued) (completed : Bool) :
    pump.write w none completed = ok (.Stopped,w) ∧
    pump.write w (some (some q)) false = ok (.Stopped,w) ∧
    pump.write w (some none) completed = ok (.End .Closed,w) := by
  simp [pump.write]

theorem finish (s : Calls pump.Error) (e : pump.Error) :
    finish_read s e = ok {s with order := s.order ++ [some e]} ∧
    finish_write s e = ok {s with order := s.order ++ [some e,none]} := by
  simp [finish_read,finish_write,pump.end_routes,CallsError.shutdown]

abbrev ReadResult := Option (core.result.Result Std.Usize Std.Usize)

theorem stopped (d : Decoder) (m : Std.U64) (s : Routes) (e : Std.Usize)
    (r : ReadResult) (buf : Slice Std.U8)
    (seen : V2.Decoder.Observation) (f : V2.Header → V2.WireBytes → Option RoutingError)
    (read : Option (Except Std.Usize V2.WireBytes)) :
    pump.receive d m s (some e) r buf = ok (.Stopped,d,s) ∧
    outcome .Stopped = V2.Client.Pump.receive true seen f read := by
  simp [pump.receive,core.option.Option.is_some,V2.Client.Pump.receive,outcome]

theorem routed (d next : Decoder) (m : Std.U64) (s : Routes) (r : ReadResult) (buf : Slice Std.U8)
    (h : pump.proto.frame.Header) (payload : departure.Bytes)
    (part : pump.Decoder.next_frame d m = ok (.Ok (some (h,payload)),next)) :
    let code := match s.verdict h payload with | none => Step.Next | some err => .End (.Routed err)
    pump.receive d m s none r buf =
      ok (code,next,{s with attempted := s.attempted ++ [(h,payload)]}) := by
  cases status : s.verdict h payload <;>
    simp [pump.receive,core.option.Option.is_some,part,route,status]

theorem malformed (d next : Decoder) (m : Std.U64) (s : Routes) (r : ReadResult) (buf : Slice Std.U8)
    (e : WireError) (part : pump.Decoder.next_frame d m = ok (.Err e,next)) :
    pump.receive d m s none r buf = ok (.End (.Protocol e),next,s) := by
  simp [pump.receive,core.option.Option.is_some,part]

theorem needRead (d next : Decoder) (m : Std.U64) (s : Routes) (buf : Slice Std.U8)
    (e : Std.Usize) (part : pump.Decoder.next_frame d m = ok (.Ok none,next)) :
    pump.receive d m s none none buf = ok (.Stopped,next,s) ∧
    pump.receive d m s none (some (.Ok 0#usize)) buf = ok (.End .Closed,next,s) ∧
    pump.receive d m s none (some (.Err e)) buf = ok (.End (.Io e),next,s) := by
  simp [pump.receive,core.option.Option.is_some,part,core.convert.IntoFrom.into,
    pump.Error.Insts.CoreConvertFromUsize.from]

theorem extend (d next : Decoder) (m : Std.U64) (s : Routes) (buf : Slice Std.U8)
    (n : Std.Usize) (pos : n.val ≠ 0) (valid : n.val ≤ buf.val.length)
    (part : pump.Decoder.next_frame d m = ok (.Ok none,next))
    (xs : V2.WireBytes) (ready : Decode.Related next xs)
    (room : UScalar.inBounds .Usize (next.buf.val.length + n.val)) :
    ∃ e, pump.receive d m s none (some (.Ok n)) buf = ok (.Next,e,s) ∧ e.pos = next.pos ∧
      Decode.Related e (xs ++ (buf.val.take n.val).map U8.bv) := by
  obtain ⟨e,refilled,cursor,after⟩ := GreetingProof.advance next xs ready buf n pos valid room
  refine ⟨e,?_,cursor,after⟩
  simp [pump.receive,core.option.Option.is_some,part,Decoder.push,greeting.refill,
    core.result.Result.Insts.CoreOpsTry.branch,greeting.Decoder.push] at refilled ⊢
  revert refilled
  generalize core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ buf = input
  cases input <;> simp
  rename_i b
  cases _root_.proto.frame.FrameDecoder.push next b <;> simp

def input (buf : Slice Std.U8) : ReadResult → Option (Except Std.Usize V2.WireBytes)
  | none => none
  | some (.Err e) => some (.error e)
  | some (.Ok n) => some (.ok ((buf.val.take n.val).map U8.bv))

def fits (buf : Slice Std.U8) (xs : V2.WireBytes) : ReadResult → Prop
  | some (.Ok n) => n.val ≤ buf.val.length ∧ UScalar.inBounds .Usize (xs.length + n.val)
  | _ => True

def remaining (xs : V2.WireBytes) (seen : V2.Decoder.Observation) (buf : Slice Std.U8)
    (r : ReadResult) : V2.WireBytes :=
  match seen, input buf r with
  | .pending,some (.ok b) => xs ++ b
  | _,_ => V2.Decoder.remaining xs seen

abbrev Routing := V2.Header → V2.WireBytes → Option RoutingError

def router (f : Routing) (s : Routes) :=
  {s with verdict := fun h b => f (headerView h) (b.val.map U8.bv)}

theorem reader (d : Decoder) (xs : V2.WireBytes) (m : Std.U64) (s : Routes) (f : Routing)
    (r : ReadResult) (buf : Slice Std.U8) (buffered : Decode.Related d xs)
    (room : Decode.FitsPoll d.pos.val xs m.val) (valid : fits buf xs r) :
    let seen := V2.Decoder.poll xs m.val
    ∃ result e next, pump.receive d m (router f s) none r buf = ok (result,e,next) ∧
      outcome result = V2.Client.Pump.receive false seen f (input buf r) ∧
      e.pos.val = Decode.nextPos d.pos.val seen ∧ Decode.Related e (remaining xs seen buf r) ∧
      next.attempted.length = s.attempted.length + (match seen with | .frame .. => 1 | _ => 0) := by
  dsimp only
  obtain ⟨packet,endState,part,seen,cursor,more⟩ := Decode.pollStep buffered m room
  rw [← seen]
  cases packet with
  | Err e =>
    rw [malformed _ _ _ _ _ _ e part]
    exact ⟨_,_,_,rfl,rfl,cursor,more,rfl⟩
  | Ok packet =>
    rcases packet with _ | ⟨h,b⟩
    · have zero : endState.pos.val = 0 := cursor
      have same : Decode.Related endState xs := more
      cases r with
      | none =>
        rw [(needRead _ _ _ _ _ 0#usize part).1]
        exact ⟨_,_,_,rfl,rfl,zero,same,rfl⟩
      | some read =>
        cases read with
        | Err e =>
          rw [(needRead _ _ _ _ _ e part).2.2]
          exact ⟨_,_,_,rfl,rfl,zero,same,rfl⟩
        | Ok n =>
          by_cases h : n.val = 0
          · have z : n = 0#usize := UScalar.eq_of_val_eq h
            subst n
            rw [(needRead _ _ _ _ _ 0#usize part).2.1]
            refine ⟨_,_,_,rfl,?_,zero,?_,rfl⟩
            · simp [Decode.observe,input,V2.Client.Pump.receive,refill,outcome,named]
            · simpa [remaining,Decode.observe,input]
          · have len : endState.buf.val.length = xs.length := by
              obtain ⟨us,⟨_,rfl⟩,rfl⟩ := same
              simp [unread,zero]
            have legal := (show n.val ≤ buf.val.length ∧ _ from valid)
            obtain ⟨e,pushed,kept,rest⟩ := extend d endState m (router f s) buf n h legal.1 part xs same
              (by rw [len];exact legal.2)
            rw [pushed]
            refine ⟨_,_,_,rfl,?_,by rw [kept];exact zero,rest,rfl⟩
            have positive : ((buf.val.take n.val).map U8.bv).length ≠ 0 := by
              simp [List.length_take,Nat.min_eq_left legal.1,h]
            simp only [Decode.observe,input,V2.Client.Pump.receive]
            cases eq : (buf.val.take n.val).map U8.bv with
            | nil => simp [eq] at positive
            | cons => rfl
    · rw [routed _ _ _ _ _ _ h b part]
      simp [router,Decode.observe,V2.Client.Pump.receive]
      cases reply : f (headerView h) (b.val.map U8.bv) <;> exact ⟨rfl,cursor,more⟩

def completedWrite (w : Writer) (receipt : Option (Option Queued)) (done : Bool) :=
  match receipt with
  | some (some q) => if done then some (completed w q) else none
  | _ => none

def writes : Option (Option Queued) → Bool → List (Option (List Std.U8))
  | some (some q),true => [some q.value.val]
  | _,_ => []

theorem selected (w : Writer) (receipt : Option (Option Queued)) (done : Bool) :
    let plan := V2.Client.Pump.write (R := RoutingError) (receipt.map Option.isSome) (completedWrite w receipt done)
    ∃ r, pump.write w receipt done =
      ok (r,{w with log := w.log ++ writes receipt done ++ (if plan.2 then [none] else [])}) ∧
      outcome r = plan.1 := by
  dsimp only
  rcases receipt with _ | _ | q
  · exact ⟨.Stopped,by simp [pump.write,writes,V2.Client.Pump.write],rfl⟩
  · exact ⟨.End .Closed,by simp [pump.write,writes,V2.Client.Pump.write],rfl⟩
  cases done with
  | false => exact ⟨.Stopped,by simp [pump.write,writes,V2.Client.Pump.write,completedWrite],rfl⟩
  | true =>
    obtain ⟨r,run,result⟩ := writer w q
    exact ⟨_,run,result⟩

open V2.Client.Arrival (diagnostic)
open TerminateProof (Codec Fits view)
open V2.Client.Termination (stop)

def eventFrame (len : Std.U32) (v : departure.Bytes) : arrival.Frame :=
  ⟨⟨.Event,0#u32,len⟩,v⟩

def eventHeader (len : Std.U32) : pump.proto.frame.Header := ⟨.Event,0#u32,len⟩

def dispatchEvent (d : Decoder) (m : Std.U64) (s : Routes) (r : ReadResult) (buf : Slice Std.U8)
    (table : arrival.Locked) (p : arrival.Parser) (log : arrival.Posted) (calls : arrival.Calls)
    (len : Std.U32) (v : departure.Bytes) := do
  let (result,next,posts,answers) ← ArrivalProof.process table (eventFrame len v) p log calls
  let checked : Routes := {s with verdict := fun _ _ =>
    match result with | .Ok () => none | .Err e => some (.inl e)}
  let (effect,reader,step) ← pump.receive d m checked none r buf
  ok (next,posts,answers,effect,reader,step.attempted)

theorem pressure (d after : Decoder) (m : Std.U64) (s : Routes) (r : ReadResult) (buf : Slice Std.U8)
    (table : arrival.Locked) (pair : arrival.Pair) (available : Nat)
    (p : arrival.Parser) (log : arrival.Posted)
    (calls : arrival.Calls) (len : Std.U32) (v : departure.Bytes) (e : ArrivalProof.Numbered)
    (live : table.ended = none) (open_ : pair.sender.closed = false)
    (parsed : p.event (eventFrame len v) = .ok e)
    (room : V2.headerLen + v.val.length ≤ Std.Usize.max)
    (short : available < ArrivalProof.cost (eventFrame len v))
    (packet : pump.Decoder.next_frame d m = ok (.Ok (some (eventHeader len,v)),after))
    (actions : Calls pump.Error) (routes : terminate.Locked) (seen : terminate.Log) (codec : Codec)
    (fit : routes.ended = none → Fits codec (.Desync diagnostic)) :
    let listener := {table with events := some ⟨pair.sender,some available⟩}
    let error := pump.Error.Routed (.inl (.Desync diagnostic))
    let planned := stop (view routes) (.desync diagnostic)
    dispatchEvent d m s r buf listener p log calls len v =
      ok (listener,log,calls,.End error,after,s.attempted ++ [(eventHeader len,v)]) ∧
    finish_read actions error = ok {actions with order := actions.order ++ [some error]} ∧
    ∃ next sent, terminate.end_routes routes (.Desync diagnostic) seen codec.encode =
      ok (next,seen ++ sent) ∧ view next = planned.1 ∧ sent.length = planned.2.length ∧
      next.ended = some (routes.ended.getD (.Desync diagnostic)) := by
  intro listener error planned
  have event : ArrivalProof.process listener (eventFrame len v) p log calls =
      ok (.Err (.Desync diagnostic),listener,log,calls) := by
    rw [ArrivalProof.event listener _ p log calls live rfl rfl room,parsed]
    simp [listener,ArrivalProof.eventResult,InboxProof.decision,InboxProof.posts,open_,
      V2.Inbox.admit,V2.Inbox.reserved,Nat.not_le.mpr short,V2.Client.Arrival.receive]
  refine ⟨?_,(finish _ _).1,TerminateProof.turn _ _ _ _ fit⟩
  simp [dispatchEvent,event,error,routed _ _ _ _ _ _ _ _ packet]

end PumpProof

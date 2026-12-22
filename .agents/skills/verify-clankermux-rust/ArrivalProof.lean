import V2.Arrival
import Arrival.Funs
import WeakProof

open Aeneas Aeneas.Std Result
open V2.Client.Arrival
namespace ArrivalProof
open arrival
abbrev Numbered := arrival.proto.message.Numbered
abbrev Packet := arrival.proto.frame.FrameType
abbrev Outcome := core.result.Result Unit arrival.Error × Locked × Posted × Calls

attribute [local simp] Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

def process (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls) : Result Outcome := do
  let w ← inbox.event_width
  route s f p w posts calls

theorem dimensions :
    inbox.event_width = ok 504#usize ∧ EVENT_QUEUE_BYTES = ok 1048576#usize ∧ capacity = 1048576 := by
  have multiply := UScalar.mul_spec (x := 1024#usize) (y := 1024#usize) (by scalar_tac)
  refine ⟨rfl,?_,rfl⟩
  unfold EVENT_QUEUE_BYTES
  cases run : 1024#usize * 1024#usize <;> simp [run] at multiply ⊢
  exact UScalar.eq_of_val_eq (by scalar_tac)

def listener (pair : Pair) : Port := ⟨pair.sender,some capacity⟩

theorem subscribe (s : Locked) (pair : Pair) :
    events s pair = ok (pair.sender.key,{s with events := listen s.ended.isSome s.events (listener pair)}) := by
  rcases s with ⟨_,_,_|reason⟩ <;>
    simp [events,dimensions.2.1,channel,core.option.Option.is_none,V2.Client.Arrival.listen,listener,capacity]

theorem stopped (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls)
    (ended : s.ended ≠ none) : process s f p posts calls = ok (.Ok (),s,posts,calls) := by
  obtain ⟨reason,h⟩ := Option.ne_none_iff_exists'.mp ended
  simp [process,dimensions.1,route,core.option.Option.is_some,h]

theorem other (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls)
    (live : s.ended = none) (zero : f.header.channel = 0#u32)
    (except : f.header.frame_type ∉ ([.Reply,.Error,.Event] : List Packet)) :
    process s f p posts calls = ok (.Err (.Unexpected f.header.frame_type),s,posts,calls) := by
  cases kind : f.header.frame_type <;>
    simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind] at except ⊢

def complete (s : Locked) (id : Std.I64) (answer : Response) (posts : Posted) (calls : Calls) : Outcome :=
  let (selected,left) := takeReply s.pending id
  let after := match selected with
    | none => calls
    | some tx => calls ++ [(tx.key,answer,tx.accepted answer)]
  (.Ok (),{s with pending := left},posts,after)

theorem reply (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls)
    (live : s.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Reply) :
    process s f p posts calls = ok (match p.reply f with
      | .error e => (.Err (.Decode e),s,posts,calls)
      | .ok r => complete s r.id (.Ok r.result) posts calls) := by
  cases parse : p.reply f <;> simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind,
    Frame.reply,decoded,parse,RemainingEndpointResultValueErrorMessage.remove,complete,takeReply]
  split <;> rename_i eq <;> simp only [eq,EndpointResultValueErrorMessage.complete,bind_ok]

theorem error (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls)
    (live : s.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Error) :
    process s f p posts calls = ok (match p.error f with
      | .error e => (.Err (.Decode e),s,posts,calls)
      | .ok r => match r.id with
        | none => (.Err (.Server r),s,posts,calls)
        | some id => complete s id (.Err r) posts calls) := by
  cases parse : p.error f <;> simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind,
    Frame.error,decoded,parse,RemainingEndpointResultValueErrorMessage.remove,complete,takeReply]
  split <;> rename_i eq <;> simp only [eq]
  split <;> rename_i selected <;> simp only [selected,EndpointResultValueErrorMessage.complete,bind_ok]

theorem routedError (s : Locked) (f : Frame) (p : Parser) (posts : Posted) (calls : Calls)
    (e : arrival.proto.message.ErrorMessage) (live : s.ended = none) (zero : f.header.channel = 0#u32)
    (kind : f.header.frame_type = .Error) (parsed : p.error f = .ok e) :
    process s f p posts calls = ok (match channelError s.pending e.id e with
      | .error reason => (.Err (.Server reason),s,posts,calls)
      | .ok (target,left) =>
        let log := match target with
          | none => calls
          | some (tx,reason) => calls ++ [(tx.key,.Err reason,tx.accepted (.Err reason))]
        (.Ok (),{s with pending := left},posts,log)) := by
  rw [error s f p posts calls live zero kind,parsed]
  cases id : e.id with
  | none => simp [id,channelError]
  | some k =>
    simp only [channelError,complete,id]
    rcases takeReply s.pending k with ⟨_|tx,left⟩ <;> rfl

theorem ignored (s : Locked) (id : Std.I64) (answer : Response) (posts : Posted) (calls : Calls)
    (absent : ∀ tx, (id,tx) ∉ s.pending) :
    complete s id answer posts calls = (.Ok (),s,posts,calls) := by
  simp [complete,V2.Client.Arrival.ignored s.pending id absent]

theorem duplicate (s : Locked) (id : Std.I64) (one two : Response) (posts : Posted) (calls : Calls) :
    let (_,left,_,sent) := complete s id one posts calls
    complete left id two posts sent = (.Ok (),left,posts,sent) := by
  dsimp only
  apply ignored
  simp [complete,takeReply]

open InboxProof (posts decision)

def cost (f : Frame) := V2.Inbox.charge 504 f.payload.val.length

def eventResult (s : Locked) (tx : arrival.Port) (f : Frame) (e : Numbered) (seen : Posted) (calls : Calls) :
    Outcome :=
  let (next,error) := receive tx (decision tx e (cost f))
  ((match error with | none => .Ok () | some msg => .Err (.Desync msg)),
    {s with events := next},posts tx e (cost f) seen,calls)

theorem event (s : Locked) (f : Frame) (p : Parser) (seen : Posted) (calls : Calls)
    (live : s.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Event)
    (room : V2.headerLen + f.payload.val.length ≤ Std.Usize.max) :
    process s f p seen calls = ok (match p.event f with
      | .error e => (.Err (.Decode e),s,seen,calls)
      | .ok e => match s.events with
        | none => (.Ok (),s,seen,calls)
        | some tx => eventResult s tx f e seen calls) := by
  unfold V2.headerLen at room
  obtain ⟨n,sum,amount⟩ := specResult
    (UScalar.add_spec (x := 10#usize) (y := alloc.vec.Vec.len f.payload) (by scalar_tac))
  have charged : n.val + (504#usize).val = cost f := by
    simp [cost,V2.Inbox.charge,V2.headerLen,amount]
  cases parse : p.event f with
  | error e => simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind,Frame.event,decoded,parse]
  | ok e =>
    cases current : s.events with
    | none => simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind,Frame.event,decoded,parse,current]
    | some tx =>
      have post := InboxProof.transmit tx e n 504#usize seen
      rw [charged] at post
      cases verdict : decision tx e (cost f) <;>
        simp [process,dimensions.1,route,core.option.Option.is_some,live,zero,kind,Frame.event,decoded,parse,current,
          arrival.proto.frame.HEADER_LEN,sum,Port.post,post,verdict,eventResult,InboxProof.reply,receive,
          core.convert.IntoFrom.into,arrival.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
          Rendezvous.bytesRoundtrip,diagnostic]
      all_goals rw [← current,← live]

theorem replaced (s : Locked) (first second : Pair) (live : s.ended = none) :
    let changed := {s with events := some (listener first)}
    events s first = ok (first.sender.key,changed) ∧
      events changed second = ok (second.sender.key,{s with events := some (listener second)}) := by
  simp [subscribe,live,V2.Client.Arrival.listen]

theorem eventFields (s : Locked) (f : Frame) (e : Numbered) (tx : arrival.Port)
    (seen : Posted) (calls : Calls)
    (open_ : tx.tx.closed = false) (reserved : V2.Inbox.reserved tx.permits (cost f) = true) :
    let sent := tx.tx.accepts ⟨e,some (cost f)⟩
    eventResult s tx f e seen calls =
      (.Ok (),{s with events := if sent then some tx else none},
        seen ++ [(tx.tx.key,e,some (cost f),sent)],calls) := by
  cases accept : tx.tx.accepts ⟨e,some (cost f)⟩ <;>
    simp [eventResult,decision,V2.Inbox.admit,open_,reserved,accept,receive,posts]

theorem overflow (r : Locked) (pair : Pair) (f : Frame) (e : Numbered)
    (p : Parser) (seen : Posted) (calls : Calls)
    (live : r.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Event)
    (parsed : p.event f = .ok e) (room : V2.headerLen + f.payload.val.length ≤ Std.Usize.max)
    (open_ : pair.sender.closed = false) (large : capacity < cost f) :
    let s := {r with events := some (listener pair)}
    events r pair = ok (pair.sender.key,s) ∧
      process s f p seen calls = ok (.Err (.Desync diagnostic),s,seen,calls) := by
  intro s
  have no : V2.Inbox.reserved (some capacity) (cost f) = false := by
    simp [V2.Inbox.reserved,Nat.not_le.mpr large]
  refine ⟨by simp [s,subscribe,live,V2.Client.Arrival.listen],?_⟩
  rw [event s f p seen calls live zero kind room,parsed]
  simp [s,eventResult,listener,decision,open_,V2.Inbox.admit,receive,posts,no]

theorem callback (r : Locked) (tx : Endpoint Response) (id : Std.I64) (answer : Response)
    (seen : Posted) (calls : Calls) (free : ∀ other, (id,other) ∉ r.pending) :
    complete {r with pending := (id,tx) :: r.pending} id answer seen calls =
      (.Ok (),r,seen,calls ++ [(tx.key,answer,tx.accepted answer)]) := by
  have keep := congrArg Prod.snd (V2.Client.Arrival.ignored r.pending id free)
  simp only [takeReply] at keep
  simp [complete,takeReply,keep]

theorem matched (c next : departure.Connection) (method : Str) (params : departure.Object)
    (r : Locked) (tx : Endpoint Response) (value : Std.Usize) (f : Frame) (p : Parser)
    (seen : Posted) (calls : Calls) (free : ∀ other, (c.env.next,other) ∉ r.pending)
    (paired : tx.key.val = c.env.reply) (initial : c.env.atLock = none)
    (offered : (Outgoing.before c).send_json .Request 0#u32 (Outgoing.payload c method params) = ok (.Ok (),next))
    (live : r.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Reply)
    (parsed : p.reply f = .ok ⟨c.env.next,value⟩) :
    c.begin method params = ok (.Ok ⟨c.env.next,tx.key.val⟩,next) ∧
    (Outgoing.before c).sent = c.sent ++ [.allocate c.env.next,.pair tx.key.val,.locked,
      .insert c.env.next tx.key.val] ∧
    process {r with pending := (c.env.next,tx) :: r.pending} f p seen calls =
      ok (.Ok (),r,seen,calls ++ [(tx.key,.Ok value,tx.accepted (.Ok value))]) := by
  refine ⟨by simp [Outgoing.begin,initial,offered,paired],
    by simp [Outgoing.before,Outgoing.after,Outgoing.allocated,paired],?_⟩
  rw [reply {r with pending := (c.env.next,tx) :: r.pending} f p seen calls live zero kind,parsed]
  exact congrArg ok (callback r tx _ _ _ _ free)

theorem failure (r : Locked) (tx : Endpoint Response) (id : Std.I64) (f : Frame) (p : Parser)
    (e : arrival.proto.message.ErrorMessage) (seen : Posted) (calls : Calls)
    (free : ∀ other, (id,other) ∉ r.pending)
    (live : r.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Error)
    (parsed : p.error f = .ok e) (specific : e.id = some id) :
    process {r with pending := (id,tx) :: r.pending} f p seen calls =
      ok (.Ok (),r,seen,calls ++ [(tx.key,.Err e,tx.accepted (.Err e))]) := by
  rw [error {r with pending := (id,tx) :: r.pending} f p seen calls live zero kind,parsed]
  simp only [specific]
  exact congrArg ok (callback r tx _ _ _ _ free)

theorem limit (f : Frame) :
    V2.Inbox.reserved (some capacity) (cost f) = true ↔ f.payload.val.length ≤ 1048062 := by
  simp [V2.Inbox.reserved,cost,V2.Inbox.charge,V2.headerLen,capacity]
  constructor
  · rintro ⟨_,_⟩;omega
  · intro h;refine ⟨?_,by omega⟩
    exact decide_eq_true (by omega)

theorem exact (r : Locked) (pair : Pair) (f : Frame) (e : Numbered)
    (p : Parser) (seen : Posted) (calls : Calls)
    (live : r.ended = none) (zero : f.header.channel = 0#u32) (kind : f.header.frame_type = .Event)
    (parsed : p.event f = .ok e) (bytes : f.payload.val.length = 1048062)
    (open_ : pair.sender.closed = false) (okPost : pair.sender.accepts ⟨e,some capacity⟩ = true) :
    let s := {r with events := some (listener pair)}
    process s f p seen calls =
      ok (.Ok (),s,seen ++ [(pair.sender.key,e,some capacity,true)],calls) := by
  intro s
  have room : V2.headerLen + f.payload.val.length ≤ Std.Usize.max := by
    simp [V2.headerLen,bytes]
    scalar_tac
  have equal : cost f = capacity := by
    rw [cost,bytes];rfl
  rw [event s f p seen calls live zero kind room,parsed]
  have charged := eventFields s f e (listener pair) seen calls open_ ((limit f).mpr bytes.le)
  rw [equal] at charged
  simp [s,listener,okPost] at charged
  exact congrArg ok charged

end ArrivalProof

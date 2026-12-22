import V2.CliLink
import CliLink.Funs
import ClientReply
import Reopen
import Outgoing
open Aeneas Aeneas.Std Result
namespace CliLinkProof
open cli_link V2.Client.CliLink

def failure : cli_link.Error → Failure
  | .Io _ => .io
  | .Protocol _ => .protocol
  | .Server _ => .server
  | .Desync _ => .desync
  | .Closed => .closed

def offline (s : Shell) :=
  {s with disconnected_at := some (s.disconnected_at.getD s.outer)}

theorem lost (s : Shell) (ws : Option Dimensions) (e : Option cli_link.Error) :
    cli_link.next (.Lost e) s ws = ok (if V2.Client.CliLink.retry (e.map failure) then (.Down,offline s)
      else match e with | none => (.Down,offline s) | some reason => (.Failed reason,s)) := by
  cases h : s.disconnected_at <;> rcases e with _ | (_ | _ | _ | _ | _)
  all_goals simp [cli_link.next,offline,h,cli_link.core.option.Option.get_or_insert,
    cli_link.core.option.Option.get_or_insert_with,
    cli_link.core.option.Option.get_or_insert.closure.Insts.CoreOpsFunctionFnOnceTupleT.call_once,
    failure,V2.Client.CliLink.retry]

theorem reconnects (s : Shell) (ws : Option Dimensions) (e : Option cli_link.Error) :
    cli_link.next (.Lost e) s ws = ok (.Down,offline s) ↔ V2.Client.CliLink.retry (e.map failure) := by
  rw [lost]
  cases e with
  | none => exact iff_of_true rfl rfl
  | some e => cases e <;> simp [failure,V2.Client.CliLink.retry]

theorem refused (s : Shell) (ws : Option Dimensions) (e : cli_link.Error) :
    cli_link.next (.Refused e) s ws = ok (.Failed e,s) := by
  cases e <;> rfl

theorem connected (s : Shell) (ws : Option Dimensions) (c : Connection) (d : proto.message.Size)
    (sampled : outer_size ws = ok d) :
    cli_link.next (.Connected c) s ws = ok ((match c.opening true s.opts.read_only d with
      | .Ok frames => .Up c frames | .Err _ => .Down),{s with outer := d,activity := []}) := by
  simp [cli_link.next,cli_link.open,sampled,activity.Activity.default]; cases c.opening true s.opts.read_only d <;> rfl

theorem retry (r : core.result.Result Connection cli_link.Error) :
    cli_link.retry r = ok (match r with
      | .Ok _ => some r
      | .Err e => if V2.Client.CliLink.retry (some (failure e)) then none else some r) := by
  cases r with
  | Ok => rfl
  | Err e => cases e <;> rfl

def up : Link → Bool
  | .Up .. => true
  | .Down .. => false

def enabled : Link → Bool
  | .Up c _ => Handshake.negotiated c.welcome
  | .Down _ => false

def record (l : Link) (calls : List (Attempt × Bool)) :=
  match l with
  | .Up c r => Link.Up {c with calls := c.calls ++ calls} r
  | .Down _ => l

def attempts : Link → Nat
  | .Up c _ => c.calls.length
  | .Down _ => 0

def decision (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) : Batch :=
  let (first,last) := match l with
    | .Up c _ => (succeeded c.report_result,succeeded c.send_result)
    | .Down _ => (false,false)
  batch (up l) s.opts.read_only b.val.length (enabled l) (s.observe s.activity b.val) first last

def observed (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :=
  if send (up l) s.opts.read_only b.val.length && enabled l
  then {s with activity := s.activity ++ [b.val]} else s

def claim (s : Shell) : Attempt := .Viewport .Viewport 1#u32 ⟨s.outer,some .Claim,none⟩

def trace (s : Shell) (b : alloc.vec.Vec Std.U8) : Batch → List (Attempt × Bool)
  | .quiet => []
  | .input queued => [(.Input .Input 1#u32 b,queued)]
  | .claimOnly => [(claim s,false)]
  | .claimed queued => [(claim s,true),(.Input .Input 1#u32 b,queued)]

private theorem keyBatch (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    s.input l b.deref = ok (observed s l b,record l (trace s b (decision s l b))) := by
  have same : b.deref = b.slice := by apply Slice.ext;simp [alloc.vec.Vec.deref];rfl
  have eq : b.slice.val = b.val := rfl
  cases l with
  | Down => simp [Shell.input,observed,up,send,writable,record]
  | Up c r =>
    simp [Shell.input,same,eq,core.slice.Slice.is_empty,decision,batch,observed,enabled,up,send,writable,
      active_size,Handshake.advertisedSize,activity.Activity.typed,cli_link.report,Connection.send_json,
      Connection.post,Connection.send,CHANNEL,record]
    cases h : c.report_result <;> split_ifs <;>
      simp_all [trace,claim,succeeded,core.result.Result.is_err] <;> rw [← h]

theorem input (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    keyboard s l (.Send b) = ok (false,observed s l b,record l (trace s b (decision s l b))) := by
  simp [keyboard,keyBatch]

theorem detach (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    keyboard s l (.Detach b) = ok (true,observed s l b,record l (trace s b (decision s l b))) := by
  simp [keyboard,keyBatch]

theorem inputCount (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    (do let (_,_,next) ← keyboard s l (.Send b); ok (attempts next)) =
      ok (attempts l + match decision s l b with | .quiet => 0 | .claimed _ => 2 | _ => 1) := by
  rw [input]
  cases l with
  | Down => simp [decision,batch,up,send,writable,attempts,record]
  | Up c r => cases decision s (.Up c r) b <;> simp [attempts,trace,record]

def raw (w : Dimensions) : Window :=
  ⟨w.ws_col.val,w.ws_row.val,w.ws_xpixel.val,w.ws_ypixel.val⟩

def seen (d : cli_link.proto.message.Size) : V2.Size.Report :=
  ⟨⟨d.cols.val,d.rows.val⟩,d.cell_width.map (·.val),d.cell_height.map (·.val),none⟩

private theorem pixels (p n : Std.U16) (pos : 1 ≤ n.val) :
    ∃ x, outer_size.closure_1.Insts.CoreOpsFunctionFnPairU16U16OptionU32.call () (p,n) = ok x ∧
    x.map (·.val) = cell p.val n.val := by
  simp [outer_size.closure_1.Insts.CoreOpsFunctionFnPairU16U16OptionU32.call,core.bool.Bool.then,
    outer_size.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32.call_once,cell]
  split
  · obtain ⟨q,div,v⟩ := UScalar.div_spec p (y := n) (by scalar_tac)
    refine ⟨some (core.convert.num.FromU32U16.from q),?_,?_⟩
    · simp [div]
    · simp;constructor <;> scalar_tac
  · simp_all

theorem measured (ws : Option Dimensions) :
    ∃ d, cli_link.outer_size ws = ok d ∧ seen d = outer (ws.map raw) := by
  cases ws with
  | none =>
    refine ⟨⟨80#u16,24#u16,none,none⟩,?_,?_⟩
    · simp [cli_link.outer_size,cli_link.core.option.Option.map_or,cli_link.core.option.Option.and_then]
    simp [outer,seen]
  | some w =>
    let cols := max w.ws_col 1#u16
    let rows := max w.ws_row 1#u16
    obtain ⟨x,hx,vx⟩ := pixels w.ws_xpixel cols (by simp [cols])
    obtain ⟨y,hy,vy⟩ := pixels w.ws_ypixel rows (by simp [rows])
    refine ⟨⟨cols,rows,x,y⟩,?_,?_⟩
    · simp [cli_link.outer_size,cli_link.core.option.Option.map_or,cli_link.core.option.Option.and_then,
        outer_size.closure.Insts.CoreOpsFunctionFnOnceTupleDimensionsPairU16U16.call_once,
        outer_size.closure_2.Insts.CoreOpsFunctionFnOnceTupleDimensionsOptionU32.call_once,
        outer_size.closure_3.Insts.CoreOpsFunctionFnOnceTupleDimensionsOptionU32.call_once,
        core.cmp.impls.OrdU16.max,lift]
      have col : (if 1 < w.ws_col.val then w.ws_col else 1#u16) = cols := by
        simp [cols,max_def];split_ifs <;> scalar_tac
      have row : (if 1 < w.ws_row.val then w.ws_row else 1#u16) = rows := by
        simp [rows,max_def];split_ifs <;> scalar_tac
      simp [col,row,hx,hy]
    · simp [seen,vx,vy,outer,raw,cols,rows,Nat.max_comm]

def window (s : Shell) (l : Link) :=
  viewport (up l) s.opts.read_only (enabled l) s.disconnected_at.isSome

def posted (l : Link) (d : proto.message.Size) (u : Update) :=
  match l,u with
  | .Up c _, .follow => record l [(.Viewport .Viewport 1#u32 ⟨d,some .Follow,none⟩,succeeded c.report_result)]
  | .Up c _, .legacy => record l [(.Viewport .Viewport 1#u32 ⟨d,none,none⟩,succeeded c.report_result)]
  | _, _ => l

theorem resized (s : Shell) (l : Link) (ws : Option Dimensions) (d : proto.message.Size)
    (sampled : outer_size ws = ok d) :
    cli_link.resize s l ws = ok ({s with outer := d,painted := some d},posted l d (window s l)) := by
  cases l with
  | Down => simp [cli_link.resize,sampled,Shell.paint,Shell.window_change,posted]
  | Up c r =>
    cases a : Handshake.negotiated c.welcome <;> cases h : s.opts.read_only <;>
      cases p : s.disconnected_at <;>
      simp [cli_link.resize,sampled,Shell.paint,Shell.window_change,active_size,Handshake.advertisedSize,
        cli_link.core.bool.Bool.then_some,core.option.Option.is_none,cli_link.report,
        a,h,p,window,posted,up,enabled,viewport,writable,Connection.send_json,Connection.post,CHANNEL,record]

theorem report (s : Shell) (l : Link) (ws : Option Dimensions) :
    ∃ d, seen d = outer (ws.map raw) ∧
      cli_link.resize s l ws = ok ({s with outer := d,painted := some d},posted l d (window s l)) := by
  obtain ⟨d,called,values⟩ := measured ws
  exact ⟨d,values,resized s l ws d called⟩

theorem viewportCount (s : Shell) (l : Link) (ws : Option Dimensions) :
    (do let (_,next) ← cli_link.resize s l ws; ok (attempts next)) =
      ok (attempts l + (window s l != .silent).toNat) := by
  obtain ⟨d,_,run⟩ := report s l ws
  rw [run]
  cases l with
  | Down => simp [window,up,viewport,writable,attempts,posted]
  | Up c r => cases window s (.Up c r) <;> simp [attempts,posted,record]

private theorem pixelsEqual (x y : Option Std.U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y =
      ok (decide (x.map UScalar.val = y.map UScalar.val)) := by
  cases x <;> cases y <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  constructor <;> scalar_tac

private theorem different (x y : proto.message.Size) :
    core.cmp.PartialEq.ne.trait_default proto.message.Size.Insts.CoreCmpPartialEqSize x y =
      ok (seen x != seen y) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    proto.message.Size.Insts.CoreCmpPartialEqSize.eq,pixelsEqual]
  split_ifs <;> simp [seen] <;> grind [UScalar.eq_of_val_eq]

def running : Option Session → Option V2.Size.Policy
  | some ⟨.Running,⟨.Latest,_⟩⟩ => some .latest
  | some ⟨.Running,⟨.Smallest,_⟩⟩ => some .smallest
  | some ⟨.Running,⟨.Fixed,_⟩⟩ => some .fixed
  | _ => none

def back (s : Shell) (l : Link) (session : Option Session) :=
  restored (up l) s.opts.read_only (enabled l) (s.disconnected_at.map seen) (seen s.outer) (running session)

theorem attached (s : Shell) (l : Link) (session : Option Session) :
    s.attached l session = ok ({s with disconnected_at := none},posted l s.outer (back s l session)) := by
  cases p : s.disconnected_at with
  | none => simp [Shell.attached,back,p,core.option.Option.take,restored,posted]
  | some before =>
    cases l with
    | Down => simp [Shell.attached,p,core.option.Option.take,posted]
    | Up c r =>
      simp [Shell.attached,back,p,core.option.Option.take,up,enabled,active_size,
        Handshake.advertisedSize,different,cli_link.report,Connection.send_json,Connection.post,CHANNEL]
      cases session with
      | none => simp [restored,running,posted]
      | some a =>
        obtain ⟨status,policy,owner⟩ := a
        cases status <;> cases policy <;>
          simp [proto.message.Status.Insts.CoreCmpPartialEqStatus.eq,core.cmp.PartialEq.ne.trait_default,
            core.cmp.PartialEq.ne.default,proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy.eq,
            running,restored,writable,posted,record,proto.message.SizePolicy.read_discriminant,proto.message.Status.read_discriminant] <;>
          split_ifs <;> simp_all

def sessionView (a : client_step.proto.message.Session) : Session :=
  let status := match a.status with
    | .Running => proto.message.Status.Running
    | .Exited => .Exited
    | .Restored => .Restored
  let policy := match a.size.policy with
    | .Latest => proto.message.SizePolicy.Latest
    | .Smallest => .Smallest
    | .Fixed => .Fixed
  ⟨status,policy,a.size.owner⟩

theorem accepted {H : Type} (h : client_step.Handler H) (d : core.default.Default H)
    (initial next : client_step.Attachment H) (a : client_step.proto.message.Attached)
    (f g : client_step.Factory H)
    (defaulted : ∀ n, a.snapshot_bytes = some n → ∃ v, d.default = ok v)
    (handled : initial.attached h d a f = ok (.Ok (),next,g))
    (s : Shell) (l : Link) (stay : s.reopen = false) :
    next.session = some a.session ∧
    cli_link.after s l .Attached (next.session.map sessionView) =
      ok (false,{s with disconnected_at := none},posted l s.outer (back s l (some (sessionView a.session)))) := by
  have saved : next.session = some a.session := by
    cases bytes : a.snapshot_bytes with
    | none =>
      rw [Handshake.resume h d initial a f bytes] at handled
      simp at handled
      rw [← handled.2.1]; rfl
    | some n =>
      obtain ⟨v,defaulted⟩ := defaulted n bytes
      cases made : f.create v with
      | none =>
        rw [(Handshake.failed h d initial a f n bytes v defaulted made).2] at handled
        simp at handled
      | some seed =>
        rw [(Handshake.snapshot h d initial a f n bytes v defaulted seed made).2] at handled
        simp at handled
        rw [← handled.2.1]; split <;> rfl
  refine ⟨saved,?_⟩
  simp [cli_link.after,stay,cli_link.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    cli_link.proto.frame.FrameType.read_discriminant,saved,attached]

theorem otherFrame (s : Shell) (l : Link) (kind : cli_link.proto.frame.FrameType)
    (session : Option Session) (stay : s.reopen = false) (other : kind ≠ .Attached) :
    cli_link.after s l kind session = ok (false,s,l) := by
  cases kind <;> simp_all [cli_link.after,cli_link.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    cli_link.proto.frame.FrameType.read_discriminant]

theorem opening {H : Type} (h : client_step.Handler H) (defaultH : core.default.Default H)
    (session : String) (s : client_step.Attachment H) (conn : client_step.Connection)
    (ws : Option Dimensions) (readonly auto : Bool) :
    ∃ d n, cli_link.outer_size ws = ok d ∧ seen d = outer (ws.map raw) ∧
      let cli : client_step.Login := ⟨⟨session,readonly⟩,⟨d.cols,d.rows,d.cell_width,d.cell_height⟩⟩
      let request := Handshake.cli auto conn.welcome cli s
      (if auto then client_step.again else client_step.initial) h defaultH cli s conn =
        ok ((1#u32,request),Handshake.put s conn.welcome n) ∧
      request.profile = none ∧ request.resume = Handshake.live s ∧
      request.viewport = (if offerSize auto (Handshake.negotiated conn.welcome) readonly
        then some cli.outer else none) := by
  obtain ⟨d,called,values⟩ := measured ws
  let cli : client_step.Login := ⟨⟨session,readonly⟩,⟨d.cols,d.rows,d.cell_width,d.cell_height⟩⟩
  obtain ⟨n,submitted,_,_,_,profile,resume,dims⟩ := Handshake.submitted h defaultH auto cli s conn
  refine ⟨d,n,called,values,?_,profile,resume,dims⟩
  cases auto <;> exact submitted

theorem desync (text : String) (s : client_step.Shell) (shell : Shell) (l : Link)
    (kind : cli_link.proto.frame.FrameType) (session : Option Session) :
    client_step.following s (.Err (.Desync text)) none = ok (.Fresh,{s with reopen := false}) ∧
    cli_link.after {shell with reopen := true} l kind session =
      ok (true,offline {shell with reopen := false},l) := by
  refine ⟨by simp [client_step.following],?_⟩
  simp [cli_link.after,cli_link.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    cli_link.core.option.Option.get_or_insert,cli_link.core.option.Option.get_or_insert_with,offline]
  cases shell.disconnected_at <;> simp [cli_link.core.option.Option.get_or_insert.closure.Insts.CoreOpsFunctionFnOnceTupleT.call_once]

def forward (c : departure.Connection) (id : cli_link.proto.message.Viewport → Nat) :
    Attempt → Result (core.result.Result Unit departure.Error × departure.Connection)
  | .Input .Input ch body => c.send .Input ch body.deref
  | .Viewport .Viewport ch body => c.send_json .Viewport ch (.other (id body))
  | _ => .fail .panic

def offered (c : departure.Connection) (id : proto.message.Viewport → Nat)
    (a : Attempt) (queued : Bool) (bytes : departure.Bytes) : Prop :=
  forward c id a = ok (Outgoing.post c bytes) ∧ queued = (c.env.sent bytes).isNone

private theorem offerReport (c : departure.Connection) (id : proto.message.Viewport → Nat)
    (v : proto.message.Viewport) :
    let bytes := c.env.encode .Viewport 1#u32 (.other (id v))
    offered c id (.Viewport .Viewport 1#u32 v) (c.env.sent bytes).isNone bytes :=
  ⟨(Outgoing.bypass c .Viewport 1#u32 (Slice.from [] (by simp)) (.other (id v))
    (by intro h;cases h)).2,rfl⟩

def offeredInput (c : departure.Connection) (id : proto.message.Viewport → Nat)
    (b : alloc.vec.Vec Std.U8) (queued : Bool) : Prop :=
  ∃ bytes, c.env.pack .Input 1#u32 b.deref = ok bytes ∧
    offered c id (.Input .Input 1#u32 b) queued bytes

theorem rawInput (s : Shell) (c : Connection) (r : Receiver) (b : alloc.vec.Vec Std.U8)
    (upstream : departure.Connection) (id : proto.message.Viewport → Nat)
    (allowed : s.opts.read_only = false) (present : b.val ≠ []) :
    let v := upstream.env.encode .Viewport 1#u32 (.other (id ⟨s.outer,some .Claim,none⟩))
    let wants := Handshake.negotiated c.welcome && s.observe s.activity b.val
    let l := Link.Up c r
    let plan := decision s l b
    (wants → succeeded c.report_result = (upstream.env.sent v).isNone) →
    (¬wants ∨ succeeded c.report_result → ∃ bytes, upstream.env.pack .Input 1#u32 b.deref = ok bytes ∧
      succeeded c.send_result = (upstream.env.sent bytes).isNone) →
    keyboard s l (.Send b) = ok (false,observed s l b,record l (trace s b plan)) ∧
    match plan with
    | .quiet => False
    | .input queued => offeredInput upstream id b queued
    | .claimOnly => offered upstream id (claim s) false v
    | .claimed queued => offered upstream id (claim s) true v ∧
        offeredInput (Outgoing.post upstream v).2 id b queued := by
  intro v wants l plan first last
  refine ⟨input s l b,?_⟩
  have raw (a : departure.Connection) (same : a.env = upstream.env)
      (yes : ¬wants ∨ succeeded c.report_result) : offeredInput a id b (succeeded c.send_result) := by
    obtain ⟨bytes,packed,result⟩ := last yes
    rw [← same] at packed result
    refine ⟨bytes,packed,?_,result⟩
    have sent := (Outgoing.bypass a .Input 1#u32 b.deref (.other 0) (by intro h;cases h)).1
    simpa [forward,departure.tag,packed] using sent
  have posted := offerReport upstream id ⟨s.outer,some .Claim,none⟩
  change offered upstream id (claim s) (upstream.env.sent v).isNone v at posted
  have expected : plan = (if wants then if succeeded c.report_result then .claimed (succeeded c.send_result)
      else .claimOnly else .input (succeeded c.send_result)) := by
    simp [plan,l,decision,batch,wants,enabled,send,up,writable,allowed,present]
  rw [expected]
  by_cases w : wants
  · rw [← first w] at posted
    cases x : succeeded c.report_result <;> simp [x,w] at posted ⊢
    · exact posted
    · exact ⟨posted,raw _ rfl (.inr x)⟩
  · simpa [w] using raw upstream rfl (.inl w)

theorem windowChange (s : Shell) (c : Connection) (r : Receiver) (ws : Option Dimensions)
    (upstream : departure.Connection) (id : proto.message.Viewport → Nat) :
    ∃ d, seen d = outer (ws.map raw) ∧
      let l := Link.Up c r
      let u := window s l
      let v : proto.message.Viewport := ⟨d,if u = .follow then some .Follow else none,none⟩
      let bytes := upstream.env.encode .Viewport 1#u32 (.other (id v))
      cli_link.resize s l ws = ok ({s with outer := d,painted := some d},posted l d u) ∧
      (u ≠ .silent → succeeded c.report_result = (upstream.env.sent bytes).isNone →
        posted l d u = record l [(.Viewport .Viewport 1#u32 v,succeeded c.report_result)] ∧
        offered upstream id (.Viewport .Viewport 1#u32 v) (succeeded c.report_result) bytes) := by
  obtain ⟨d,values,run⟩ := report s (.Up c r) ws
  refine ⟨d,values,run,?_⟩
  intro sending same
  constructor
  · cases u : window s (.Up c r) <;> first | rfl | exact absurd u sending
  · rw [same];exact offerReport upstream id _

theorem delay (prev : Option Nat) (bound : prev.getD 250000000 ≤ 5000000000) :
    cli_link.delay prev = ok (pause prev) := by
  have mul (n : Nat) (cap : n ≤ 5000000000) :
      cli_link.core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul n 2#u32 = ok (n*2) := by
    simp [cli_link.core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul]
    omega
  have minWait (n : Nat) (cap : n ≤ 5000000000) :
      (do
        let d ← cli_link.core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul n 2#u32
        let limit ← core.time.Duration.from_secs 5#u64
        let backoff ← core.cmp.Ord.min.trait_default cli_link.core.time.Duration.Insts.CoreCmpOrd d limit
        ok (n,backoff)) = ok (pause (some n)) := by
    simp [mul n cap,core.time.Duration.from_secs,pause,core.cmp.Ord.min.trait_default,
      core.cmp.Ord.min.default,core.cmp.Ord.min_body,core.cmp.PartialOrd.lt_body,
      core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp,compare_lt_iff_lt]
    split <;> simp <;> omega
  cases prev <;> simp [cli_link.delay,core.time.Duration.from_millis]
  · exact minWait 250000000 (by decide)
  · exact minWait _ bound

theorem turn (prev : Option Nat) (attempt : core.result.Result Connection cli_link.Error)
    (bound : prev.getD 250000000 ≤ 5000000000) :
    cli_link.turn prev attempt = (do
      let result ← cli_link.retry attempt
      ok ((pause prev).1,match result with
        | none => .Again (pause prev).2
        | some done => .Done done)) := by
  have linked : cli_link.turn prev attempt = (do
      let times ← cli_link.delay prev
      let result ← cli_link.retry attempt
      ok (times.1,match result with
        | none => .Again times.2
        | some done => .Done done)) := by
    cases attempt with
    | Ok => simp [cli_link.turn,cli_link.delay,cli_link.retry]
    | Err e => cases e <;> simp [cli_link.turn,cli_link.delay,cli_link.retry]
  simp only [linked,delay prev bound,bind_ok]

theorem failedConnect (s : Shell) (ws : Option Dimensions) (e : cli_link.Error) (prev : Option Nat) (bound : prev.getD 250000000 ≤ 5000000000) :
    match recover .connecting (failure e) (pause prev).2 with
    | .stop => cli_link.turn prev (.Err e) = ok ((pause prev).1,.Done (.Err e)) ∧
        cli_link.next (.Refused e) s ws = ok (.Failed e,s)
    | .wait carried => cli_link.turn prev (.Err e) = ok ((pause prev).1,.Again (pause prev).2) ∧
        carried = some (pause prev).2 ∧ (pause prev).2 ≤ 5000000000 ∧
        cli_link.delay (some (pause prev).2) = ok (pause carried) := by
  cases why : V2.Client.CliLink.retry (some (failure e)) <;>
    simp [recover,turn prev (.Err e) bound,retry,why,refused,ceiling prev,
      delay (some (pause prev).2) (ceiling prev)]

theorem failedOpen (s : Shell) (ws : Option Dimensions) (d : proto.message.Size)
    (sampled : outer_size ws = ok d) (c : Connection) (e : cli_link.Error) (failed : c.opening true s.opts.read_only d = .Err e) (backoff : Nat) :
    match recover .reopening (failure e) backoff with
    | .stop => cli_link.next (.Connected c) s ws = ok (.Failed e,s)
    | .wait previous => cli_link.next (.Connected c) s ws = ok (.Down,{s with outer := d,activity := []}) ∧ previous = none ∧
        cli_link.delay none = ok (pause previous) := by
  simp [recover,connected s ws c d sampled,failed,delay none (by decide)]

theorem started (opts : Options) (ws : Option Dimensions) (observe : Observation) (c : Connection) :
    ∃ d, outer_size ws = ok d ∧ seen d = outer (ws.map raw) ∧
      cli_link.start opts ws observe c = ok (⟨opts,d,none,[],observe,false,none⟩,
        c.opening false opts.read_only d) := by
  obtain ⟨d,called,values⟩ := measured ws
  exact ⟨d,called,values,by simp [cli_link.start,called,Shell.new,activity.Activity.default,cli_link.open]⟩

inductive Event where
  | attached (session : Option Session)
  | window (ws : Option Dimensions)
  | keys (b : alloc.vec.Vec Std.U8)

def ordinary : Event → Bool
  | .attached _ => false
  | _ => true

def play : List Event → Shell → Link → Result (Shell × Link)
  | [],s,l => ok (s,l)
  | .attached a :: rest,s,l => do
    let (t,m) ← s.attached l a
    play rest t m
  | .window w :: rest,s,l => do
    let (t,m) ← cli_link.resize s l w
    play rest t m
  | .keys b :: rest,s,l => do
    let (_,t,m) ← keyboard s l (.Send b)
    play rest t m

theorem sameLink (events : List Event) (s : Shell) (l : Link) (here : s.disconnected_at = none) :
    play events s l = play (events.filter ordinary) s l := by
  induction events generalizing s l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | attached a =>
      have idle : s.attached l a = ok (s,l) := by
        rw [attached]; cases s; simp_all [back,restored,posted]
      simpa [play,idle,ordinary] using ih s l here
    | window w =>
      obtain ⟨d,_,run⟩ := report s l w
      simp [List.filter_cons,ordinary,play,run]; apply ih; exact here
    | keys b =>
      simp [List.filter_cons,ordinary,play,input]; apply ih; unfold observed; split <;> exact here

theorem firstOnly (s : Shell) (l : Link) (session : Option Session) (rest : List Event) :
    play (.attached session :: rest) s l =
      play (rest.filter ordinary) {s with disconnected_at := none} (posted l s.outer (back s l session)) := by
  simp only [play,attached,bind_ok]; exact sameLink _ _ _ rfl

private theorem quiet (ws : List (Option Dimensions)) (s : Shell) (l : Link) (no : window s l = .silent) :
    ∃ t, play (ws.map Event.window) s l = ok (t,l) ∧ t.opts = s.opts ∧
      t.disconnected_at = s.disconnected_at ∧
      seen t.outer = ws.foldl (fun _ w => outer (w.map raw)) (seen s.outer) := by
  induction ws generalizing s with
  | nil => exact ⟨s,rfl,rfl,rfl,rfl⟩
  | cons w rest ih =>
    obtain ⟨d,values,run⟩ := report s l w
    have idle : posted l d .silent = l := by cases l <;> rfl
    simp only [List.map_cons,play,run,no,idle,bind_ok,List.foldl_cons,← values]
    exact ih {s with outer := d,painted := some d} no

theorem recovery (s : Shell) (e : Option cli_link.Error) (down waiting : List (Option Dimensions))
    (ws : Option Dimensions) (d : proto.message.Size) (c : Connection) (r : Receiver) (k : Connecting)
    (a : Option Session) (here : s.disconnected_at = none)
    (again : V2.Client.CliLink.retry (e.map failure)) (cap : Handshake.negotiated c.welcome)
    (sampled : outer_size ws = ok d) (opened : c.opening true s.opts.read_only d = .Ok r) :
    let last := waiting.foldl (fun _ w => outer (w.map raw)) (seen d)
    ∃ x y z t, cli_link.next (.Lost e) s ws = ok (.Down,x) ∧
      play (down.map Event.window) x (.Down k) = ok (y,.Down k) ∧
      cli_link.next (.Connected c) y ws = ok (.Up c r,z) ∧
      play (waiting.map Event.window) z (.Up c r) = ok (t,.Up c r) ∧
      seen t.outer = last ∧ t.attached (.Up c r) a = ok ({t with disconnected_at := none},
        posted (.Up c r) t.outer (restored true s.opts.read_only true (some (seen s.outer)) last (running a))) := by
  obtain ⟨y,off,opts,saved,_⟩ := quiet down (offline s) (.Down k) rfl
  simp [offline,here] at opts saved
  let z := {y with outer := d,activity := []}
  obtain ⟨t,held,same,away,last⟩ := quiet waiting z (.Up c r)
    (by simp [z,window,viewport,enabled,cap,saved])
  refine ⟨offline s,y,z,t,by simp [lost,again],off,?_,held,last,?_⟩
  · rw [← opts] at opened; rw [connected y ws c d sampled,opened]
  · rw [attached];simp [back,up,enabled,cap,same,away,last,z,saved,opts]

end CliLinkProof

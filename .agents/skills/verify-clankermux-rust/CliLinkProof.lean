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

theorem lost (e : Option cli_link.Error) :
    cli_link.next (.Lost e) = ok (if V2.Client.CliLink.retry (e.map failure) then .Down
      else match e with | none => .Down | some reason => .Failed reason) := by
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

theorem reconnects (e : Option cli_link.Error) :
    cli_link.next (.Lost e) = ok .Down ↔ V2.Client.CliLink.retry (e.map failure) := by
  rw [lost]
  cases e with
  | none => exact iff_of_true rfl rfl
  | some e => cases e <;> simp [failure,V2.Client.CliLink.retry]

theorem refused (e : cli_link.Error) : cli_link.next (.Refused e) = ok (.Failed e) := by
  cases e <;> rfl

theorem connected (c : Connection) :
    cli_link.next (.Connected c) = ok (match c.opening with
      | .Ok frames => .Up c frames | .Err _ => .Down) := by
  simp [cli_link.next, cli_link.open]; cases c.opening <;> rfl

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

def record (l : Link) (a : Attempt) :=
  match l with
  | .Up c r => Link.Up {c with calls := c.calls ++ [a]} r
  | .Down _ => l

private theorem keyBatch (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) (stop : Bool) :
    keyboard s l (if stop then .Detach b else .Send b) =
      ok (stop,if send (up l) s.opts.read_only b.val.length
        then record l (.Input .Input 1#u32 b) else l) := by
  have same : b.deref = b.slice := by apply Slice.ext;simp [alloc.vec.Vec.deref];rfl
  cases stop <;> cases l <;> cases h : s.opts.read_only <;>
    simp [keyboard,h,up,send,writable,alloc.vec.Vec.is_empty,Connection.send,Connection.post,CHANNEL,record,same]
  all_goals split <;> simp_all

theorem input (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    keyboard s l (.Send b) = ok (false,if send (up l) s.opts.read_only b.val.length
      then record l (.Input .Input 1#u32 b) else l) :=
  keyBatch s l b false

theorem detach (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    keyboard s l (.Detach b) = ok (true,if send (up l) s.opts.read_only b.val.length
      then record l (.Input .Input 1#u32 b) else l) :=
  keyBatch s l b true

def attempts : Link → Nat
  | .Up c _ => c.calls.length
  | .Down _ => 0

theorem inputCount (s : Shell) (l : Link) (b : alloc.vec.Vec Std.U8) :
    (do let (_,next) ← keyboard s l (.Send b); ok (attempts next)) =
      ok (attempts l + (send (up l) s.opts.read_only b.val.length).toNat) := by
  rw [input]
  cases l <;> cases s.opts.read_only <;> cases b.val <;> simp [attempts,up,send,writable,record]

def raw (w : Dimensions) : Window :=
  ⟨w.ws_col.val,w.ws_row.val,w.ws_xpixel.val,w.ws_ypixel.val⟩

def seen (d : cli_link.proto.message.Size) : V2.Size.Report :=
  ⟨⟨d.cols.val,d.rows.val⟩,d.cell_width.map (·.val),d.cell_height.map (·.val),none⟩

theorem resized (s : Shell) (l : Link) (ws : Option Dimensions) (d : cli_link.proto.message.Size)
    (sampled : outer_size ws = ok d) :
    cli_link.resize s l ws = ok ({s with outer := d,painted := some d},
      if writable (up l) s.opts.read_only then record l (.Viewport .Viewport 1#u32 ⟨d,none⟩) else l) := by
  cases l <;> cases h : s.opts.read_only <;>
    simp [cli_link.resize,sampled,Shell.paint,h,up,writable,Connection.send_json,Connection.post,CHANNEL,record]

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

theorem report (s : Shell) (l : Link) (ws : Option Dimensions) :
    ∃ d, seen d = outer (ws.map raw) ∧
      viewport (up l) s.opts.read_only (ws.map raw) =
        (if writable (up l) s.opts.read_only then some (seen d) else none) ∧
      cli_link.resize s l ws = ok ({s with outer := d,painted := some d},
        if (viewport (up l) s.opts.read_only (ws.map raw)).isSome
        then record l (.Viewport .Viewport 1#u32 ⟨d,none⟩) else l) := by
  obtain ⟨d,called,values⟩ := measured ws
  refine ⟨d,values,by rw [values]; rfl,?_⟩
  rw [resized s l ws d called]
  cases h : writable (up l) s.opts.read_only <;> simp [viewport,h]

theorem viewportCount (s : Shell) (l : Link) (ws : Option Dimensions) :
    (do let (_,next) ← cli_link.resize s l ws; ok (attempts next)) =
      ok (attempts l + (viewport (up l) s.opts.read_only (ws.map raw)).isSome.toNat) := by
  obtain ⟨d,_,_,run⟩ := report s l ws
  rw [run]
  cases l <;> cases s.opts.read_only <;>
    simp [attempts,up,viewport,writable,record]

theorem opening {H : Type} (h : client_step.Handler H) (defaultH : core.default.Default H)
    (session : String) (s : client_step.Attachment H) (conn : client_step.Connection)
    (ws : Option Dimensions) (readonly : Bool) :
    ∃ d n, cli_link.outer_size ws = ok d ∧ seen d = outer (ws.map raw) ∧
      let cli : client_step.Login := ⟨⟨session,readonly⟩,⟨d.cols,d.rows,d.cell_width,d.cell_height⟩⟩
      client_step.login h defaultH cli s conn =
        ok ((1#u32,Handshake.cli cli s),Handshake.put s conn.welcome n) ∧
      (Handshake.cli cli s).profile = none ∧
      (Handshake.cli cli s).viewport =
        (if writable true readonly then some cli.outer else none) := by
  obtain ⟨d,called,values⟩ := measured ws
  let cli : client_step.Login := ⟨⟨session,readonly⟩,⟨d.cols,d.rows,d.cell_width,d.cell_height⟩⟩
  obtain ⟨n,submitted,_,_,_,profile,_,dims⟩ := Handshake.submitted h defaultH cli s conn
  refine ⟨d,n,called,values,submitted,profile,?_⟩
  change (Handshake.cli cli s).viewport = _
  rw [dims]
  cases readonly <;> rfl

theorem desync (text : String) (s : client_step.Shell) :
    cli_link.next (.Lost (some (.Desync text))) = ok .Down ∧
    client_step.following s (.Err (.Desync text)) none =
      ok (.Fresh,{s with reopen := false}) := by
  simp [cli_link.next,client_step.following]

def forward (c : departure.Connection) (id : cli_link.proto.message.Viewport → Nat) :
    Attempt → Result (core.result.Result Unit departure.Error × departure.Connection)
  | .Input .Input ch body => c.send .Input ch body.deref
  | .Viewport .Viewport ch body => c.send_json .Viewport ch (.other (id body))
  | _ => .fail .panic

theorem rawInput (s : Shell) (c : Connection) (r : Receiver) (b : alloc.vec.Vec Std.U8)
    (upstream : departure.Connection) (id : cli_link.proto.message.Viewport → Nat)
    (allowed : s.opts.read_only = false) (present : b.val ≠ []) :
    ∃ a, keyboard s (.Up c r) (.Send b) = ok (false,record (.Up c r) a) ∧
      forward upstream id a = (do
        let bytes ← upstream.env.pack (departure.tag .Input) 1#u32 b.deref
        ok (Outgoing.post upstream bytes)) := by
  exact ⟨.Input .Input 1#u32 b,by simp [input,send,writable,up,allowed,present],
    (Outgoing.bypass upstream .Input 1#u32 b.deref (.other 0) (by intro h;cases h)).1⟩

theorem windowChange (s : Shell) (c : Connection) (r : Receiver) (ws : Option Dimensions)
    (upstream : departure.Connection) (id : cli_link.proto.message.Viewport → Nat)
    (allowed : s.opts.read_only = false) :
    ∃ d a, seen d = outer (ws.map raw) ∧
      cli_link.resize s (.Up c r) ws = ok ({s with outer := d,painted := some d},record (.Up c r) a) ∧
      forward upstream id a = ok (Outgoing.post upstream (upstream.env.encode
        (departure.tag .Viewport) 1#u32 (.other (id ⟨d,none⟩)))) := by
  obtain ⟨d,values,_,run⟩ := report s (.Up c r) ws
  simp [up,viewport,writable,allowed] at run
  exact ⟨d,.Viewport .Viewport 1#u32 ⟨d,none⟩,values,run,
    (Outgoing.bypass upstream .Viewport 1#u32 (Slice.from [] (by simp))
      (.other (id ⟨d,none⟩)) (by intro h;cases h)).2⟩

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

theorem failedConnect (e : cli_link.Error) (prev : Option Nat) (bound : prev.getD 250000000 ≤ 5000000000) :
    match recover .connecting (failure e) (pause prev).2 with
    | .stop => cli_link.turn prev (.Err e) = ok ((pause prev).1,.Done (.Err e)) ∧
        cli_link.next (.Refused e) = ok (.Failed e)
    | .wait carried => cli_link.turn prev (.Err e) = ok ((pause prev).1,.Again (pause prev).2) ∧
        carried = some (pause prev).2 ∧ (pause prev).2 ≤ 5000000000 ∧
        cli_link.delay (some (pause prev).2) = ok (pause carried) := by
  cases why : V2.Client.CliLink.retry (some (failure e)) <;>
    simp [recover,turn prev (.Err e) bound,retry,why,refused,ceiling prev,
      delay (some (pause prev).2) (ceiling prev)]

theorem failedOpen (c : Connection) (e : cli_link.Error) (failed : c.opening = .Err e) (backoff : Nat) :
    match recover .reopening (failure e) backoff with
    | .stop => cli_link.next (.Connected c) = ok (.Failed e)
    | .wait previous => cli_link.next (.Connected c) = ok .Down ∧ previous = none ∧
        cli_link.delay none = ok (pause previous) := by
  simp [recover,connected,failed,delay none (by decide)]

end CliLinkProof

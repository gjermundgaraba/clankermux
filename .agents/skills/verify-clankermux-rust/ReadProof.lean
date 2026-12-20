import ReadDispatch
open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof
noncomputable section

def error : ErrorCode → V2.ErrorCode
  | .ProtocolError => .protocolError
  | .VersionMismatch => .versionMismatch
  | .InvalidRequest => .invalidRequest
  | .LimitExceeded => .limitExceeded
  | .NoSuchSession => .noSuchSession
  | .NoSuchAttachment => .noSuchAttachment
  | .NotRunning => .notRunning
  | .Running => .running
  | .SignalFailed => .signalFailed
  | .EngineMismatch => .engineMismatch
  | .ChannelInUse => .channelInUse
  | .ReadOnly => .readOnly
  | .InputOverflow => .inputOverflow
  | .TooSlow => .tooSlow
  | .Cancelled => .cancelled
  | .ScopeUnavailable => .scopeUnavailable
  | .Internal => .internal

def value {α β : Type} (f : α → β) : Answer α → Except V2.ErrorCode β
  | .Ok v => .ok (f v)
  | .Err (e,_) => .error (error e)

def rendered (t : Text) : V2.Read.Text := ⟨t.text,t.truncated⟩
def source (c : Commands) : List UInt8 × Bool := (c.1.val.map (fun b => b.val.toUInt8), c.2)
def sizeOf (s : Size) : V2.Size.Dimensions := ⟨s.cols.val,s.rows.val⟩

def request (p : ReadParams) : V2.Read.Request :=
  ⟨p.session,p.scope.map scope,p.scrollback.map UScalar.val,p.format.map kind⟩

def decoded (m : Term → V2.Read.Terminal) : core.result.Result Screen String → Option V2.Read.Terminal
  | .Err _ => none
  | .Ok data => some (m data.term)

def parked (m : Term → V2.Read.Terminal) (p : Parked) : V2.Read.Body :=
  let unavailable := V2.Read.Body.parked p.offset.val none none none
  match p.snapshot_path with
  | .Err _ => unavailable
  | .Ok f => match f.stat with
    | .Err _ => unavailable
    | .Ok stamp => .parked p.offset.val (some (metadata stamp)) (decoded m f.screen) (decoded m f.full)

structure Inputs where
  commands : List V2.Command
  history : V2.History
  capacity : Nat
  terminal : Term → V2.Read.Terminal
  engine : V2.Last.Engine

def Inputs.body (i : Inputs) (s : Session) : V2.Read.Body :=
  match s.body with
  | .Live l => .live (i.terminal l.term) l.term.pos.col.val l.term.pos.row.val i.history i.capacity
  | .Parked p => parked i.terminal p

def Inputs.snapshot (i : Inputs) (s : Session) : V2.Read.Snapshot :=
  ⟨s.revision.val, sizeOf (size s),s.exited_at.isSome,i.commands,i.body s⟩

def reply (r : Read) : V2.Read.Reply :=
  ⟨r.text,r.cols.val,r.rows.val,r.cursor.map (fun c => (c.x.val,c.y.val)),r.offset.val,
    match r.status with
    | .Running => .running
    | .Restored => .restored
    | .Exited => .exited,
    r.truncated⟩

def input (i : Inputs) (s : Session) : V2.Last.Source :=
  match s.body with | .Live _ => .live i.history i.capacity | .Parked _ => .parked

structure Helpers (d : Calls) (i : Inputs) (s : Session) : Prop where
  offset : ∀ l, s.body = .Live l → i.history.bytes.length = l.stream.bytes.val
  selection : value source (d.last s) = V2.Last.select i.commands (input i s)
  replay : ∀ bytes size format scrollback budget,
    value rendered (d.replay (bytes, size, format, scrollback, budget)) =
      V2.Last.render i.engine (sizeOf size) (kind format) scrollback.val budget.val
        (bytes.val.map fun b => b.val.toUInt8)
  terminal : ∀ t rows fmt budget, rows ≠ Rows.LastCommand →
    value rendered (d.render (t,rows,fmt,budget)) =
      V2.Read.fromTerminal (i.terminal t) (region rows) (kind fmt) budget.val

theorem metadata (d : Calls) (i : Inputs) (s : Session) (helpers : Helpers d i s) (t : Text) :
    reply (response s t) = (i.snapshot s).reply (rendered t) := by
  cases e : s.body with
  | Live l =>
    simp [reply, response, rendered, Inputs.snapshot, Inputs.body, e, V2.Read.Snapshot.reply,
      V2.Read.Snapshot.status, sizeOf, helpers.offset l e]
    cases s.exited_at <;> rfl
  | Parked p =>
    simp [reply, response, rendered, Inputs.snapshot, Inputs.body, e, V2.Read.Snapshot.reply,
      V2.Read.Snapshot.status, sizeOf, parked]
    cases p.snapshot_path with
    | Err _ => cases s.exited_at <;> simp
    | Ok f => cases stat : f.stat <;> cases s.exited_at <;> simp [stat]

theorem last (d : Calls) (i : Inputs) (s : Session) (helpers : Helpers d i s)
    (fmt : ReadFormat) (scroll budget : Std.Usize) :
    value rendered (command d s fmt scroll budget) = (do
      let pair ← V2.Last.select i.commands (input i s)
      V2.Last.replay i.engine (sizeOf (size s)) (kind fmt) scroll.val budget.val pair) := by
  rw [← helpers.selection]
  unfold command
  cases d.last s with
  | Err e => cases e; rfl
  | Ok c =>
    rcases c with ⟨v,g⟩
    simp only [value, source, Bind.bind, Except.bind, V2.Last.replay]
    have call := helpers.replay v.deref (size s) fmt scroll budget
    rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at call
    rw [← call]
    cases d.replay (v.deref, size s, fmt, scroll, budget) <;> rfl

def Route (d : Calls) (r : Registry) (p : ReadParams) (s : Session) (i : Inputs)
    (rows : Rows) (scroll budget : Std.Usize) : Prop :=
  let k := start p rows
  let view := i.snapshot s
  let actual := path d r s k scroll budget
  match V2.Read.cacheKey p.session (region rows) (kind k.format) view.body with
  | .error e => e = .internal ∧ actual = ok (.Err (.Internal,""))
  | .ok expected => ∃ key' content, key key' = expected ∧ actual = serve d r s key' content ∧
      value rendered content = view.render (region rows) (kind k.format) i.engine scroll.val budget.val

theorem partialScreen (d : Calls) (i : Inputs) (s : Session) (h : Helpers d i s)
    (f : std.fs.File) (rows : Rows) (fmt : ReadFormat) (budget : Std.Usize) (ordinary : rows ≠ .LastCommand) :
    value rendered (frozen d f rows fmt budget) = (do
      let term ← V2.Read.observe (if V2.Read.screenOnly (region rows)
        then decoded i.terminal f.screen else decoded i.terminal f.full)
      V2.Read.fromTerminal term (region rows) (kind fmt) budget.val) := by
  unfold frozen
  by_cases zero : V2.Read.screenOnly (region rows) <;> simp only [zero,↓reduceIte]
  · cases f.screen
    · exact h.terminal _ _ _ _ ordinary
    · rfl
  · cases f.full
    · exact h.terminal _ _ _ _ ordinary
    · rfl

theorem route (d : Calls) (r : Registry) (p : ReadParams) (s : Session) (i : Inputs)
    (h : Helpers d i s) (rows : Rows) (scroll budget : Std.Usize) :
    Route d r p s i rows scroll budget := by
  have cmd := last d i s h (p.format.getD .Text) scroll budget
  cases body : s.body
  case' Parked b =>
    cases file : b.snapshot_path
    case' Err => simp [Route,start,Inputs.snapshot,Inputs.body,body,path,parked,file]
    case' Ok f =>
      cases stat : f.stat
      all_goals simp [Route,start,Inputs.snapshot,Inputs.body,body,path,
        parked,file,stat]
  case' Live => simp [Route,start,Inputs.snapshot,Inputs.body,body,path]
  all_goals
    cases rows <;> simp [V2.Read.cacheKey,region,V2.Read.observe,V2.Read.Snapshot.render,
      Bind.bind,Except.bind,pure,Except.pure]
  all_goals refine ⟨_,?_,_,rfl,?_⟩
  all_goals first
  | rfl
  | apply h.terminal; simp
  | simpa [input,body,Bind.bind,Except.bind] using cmd
  | apply partialScreen d i s h; simp

end
end ReadProof

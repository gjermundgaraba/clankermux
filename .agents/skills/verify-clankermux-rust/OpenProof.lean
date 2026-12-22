import Access
import Size
import StreamProof
import V2.Opening

open Aeneas Aeneas.Std Result entry proto.message
open V2.Opening
namespace OpenProof

def phase : gate.ChannelState → opening.ChannelState
  | .Open => .Open
  | .Ending => .Ending
  | .Finished => .Finished

def prior (h : Option gate.Handle) (sent : core.result.Result Unit Unit) :
    Result (Option opening.Previous) := do
  match h with
  | none => ok none
  | some v =>
    let state ← v.state
    ok (some ⟨phase state, sent⟩)

def attempt : opening.Attempt := ⟨none, none, none, false, false⟩

def conflict (accepted : core.result.Result Unit Unit) : Collision :=
  collision (match accepted with | .Ok _ => true | .Err _ => false)

theorem channel (h : Option gate.Handle) (ch : Std.U32) (sent : core.result.Result Unit Unit) :
    ∃ p, prior h sent = ok p ∧
      attempt.reserve ch p = ok (
        match slot (h.map _root_.Admission.handle) with
        | .free => { attempt with proceed := true }
        | .join => { attempt with joined := true, proceed := true }
        | .occupied =>
          match conflict sent with
          | .endPrevious => { attempt with ended := some .ChannelInUse, restored := p.map (ch, ·) }
          | .directError => { attempt with ended := some .ChannelInUse, error := some (ch, .ChannelInUse) }) := by
  match h with
  | none => exact ⟨none, rfl, rfl⟩
  | some v =>
    simp only [prior, _root_.Admission.state, Option.map_some, _root_.Admission.handle, slot, bind_ok]
    cases v.task <;> cases v.ended <;> cases sent <;> refine ⟨_, rfl, ?_⟩ <;>
      simp [attempt, phase, opening.Attempt.reserve, opening.Attempt.end, opening.Attempt.set_error,
        core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        core.result.Result.is_ok, conflict, collision]

def gated (p : Open) : gate.proto.message.Open :=
  ⟨p.session, p.read_only, p.viewport.map fun d => ⟨d.cols, d.rows, d.cell_width, d.cell_height⟩,
    p.profile.map (fun q => ⟨q.fg, q.bg, q.cursor,
      q.scheme.map (fun | .Light => .Light | .Dark => .Dark)⟩),
    p.resume.map (fun r => ⟨r.incarnation, r.offset, r.marker⟩)⟩

def size (d : proto.message.Size) : V2.Opening.Viewport :=
  ⟨⟨d.cols.val, d.rows.val⟩, d.cell_width.map UScalar.val, d.cell_height.map UScalar.val⟩

open Sizing (profile)
def input (r : Open) : Request :=
  ⟨r.session, r.read_only, r.viewport.map size, r.profile.map profile,
    r.resume.map fun a => ⟨a.incarnation, ⟨a.offset.val, a.marker.val⟩⟩⟩

theorem fields (p : Open) :
    let q := gated p
    q.session = p.session ∧ q.read_only = p.read_only ∧
    q.viewport.map (fun v => (v.cols, v.rows, v.cell_width, v.cell_height)) =
      p.viewport.map (fun v => (v.cols, v.rows, v.cell_width, v.cell_height)) ∧
    q.profile.map (fun v => (v.fg, v.bg, v.cursor, v.scheme.map (fun | .Dark => true | .Light => false))) =
      p.profile.map (fun v => (v.fg, v.bg, v.cursor, v.scheme.map (fun | .Dark => true | .Light => false))) ∧
    q.resume.map (fun r => (r.incarnation, r.offset, r.marker)) =
      p.resume.map (fun r => (r.incarnation, r.offset, r.marker)) := by
  rcases p with ⟨_, _, _|_, _|⟨_,_,_,_|(_|_)⟩, _|_⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem decoding (ch : Std.U32) (stop : Bool) (inbox : core.result.Result Open String) :
    let decoded := match inbox with
      | .Ok req => some (input req)
      | .Err _ => none
    ∃ reply accepted, opening.Connection.decode ⟨none⟩ ch stop inbox none = ok (⟨reply⟩, accepted) ∧
      match decode stop decoded with
      | .error .internal => reply = some (ch, .Internal) ∧ accepted = none
      | .error .invalidRequest => reply = some (ch, .InvalidRequest) ∧ accepted = none
      | .ok r => reply = none ∧ accepted.map input = some r
      | _ => False := by
  cases stop <;> cases inbox <;> simp [opening.Connection.decode, opening.Writer.error, decode,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.hint.must_use, alloc.fmt.format]
  simp [core.fmt.rt.Argument, core.fmt.Arguments]

theorem capacity (s : opening.State) (l : opening.Limits) (id : Std.U64) :
    opening.capacity s l id none = ok ((if l.attachments.val ≤ s.attached.val.length
      then .Err (.LimitExceeded, "") else .Ok ()), some id) := by
  simp [opening.capacity, lift, core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  split <;> rfl


theorem profileCopy (p : Profile) : Profile.Insts.CoreCloneClone.clone p = ok p :=
  Sizing.profileCopy p

def reflects (o : opening.Effects) (id : Std.U64) (e : Effect) : Prop :=
  match e, o.trace.val with
  | .none, [] => True
  | .profile p, [.Profile q] => p = profile q
  | .report d p, [.Record j recorded, .Report applied (.Attachment k)] =>
    j = id ∧ k = id ∧ Sizing.report ⟨recorded, none, none⟩ = ⟨d.dimensions, d.cellWidth, d.cellHeight, none⟩ ∧
    applied.intent = none ∧ Sizing.report applied = ⟨d.dimensions, d.cellWidth, d.cellHeight, p⟩
  | _, _ => False

theorem initial (r : Open) (running : Bool) (id : Std.U64) :
    ∃ o, opening.report r ⟨if running then .Ok () else .Err (), alloc.vec.Vec.new _⟩ id = ok o ∧
      reflects o id (effect (input r) running) := by
  rcases r with ⟨s, _|_, v, p, c⟩
  · cases running <;> cases v <;> cases p <;>
      simp [opening.report, opening.Effects.running, core.result.Result.is_ok, input, effect, reflects, Sizing.report, Sizing.dimensions, size,
        opening.Effects.set_profile, profileCopy, opening.Effects.record_viewport,
        opening.Effects.apply_report, alloc.vec.Vec.push, show 1 ≤ U32.max by scalar_tac, show 1 < U32.max by scalar_tac]
  · exact ⟨_, rfl, by simp [input, effect, reflects]⟩

theorem engine (hello : Option String) (expected : String)
    (bound : expected.toByteArray.size ≤ Std.U32.max)
    (fits : ∀ e ∈ hello, e.toByteArray.size ≤ Std.U32.max) :
    (do let seen ← core.option.Option.as_deref alloc.string.String.Insts.CoreOpsDerefDerefStr hello
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
            (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) seen
          (some (toStr expected bound))) = ok (decide (hello ≠ some expected)) := by
  cases hello with
  | none =>
    simp [core.option.Option.as_deref, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some e =>
    have m := fits e (by simp)
    simp only [core.option.Option.as_deref, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      alloc.string.String.as_str, dite_eq_left m]
    simp [core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpPartialEqStr.eq,
      RustString.toStr_inj]

def lookup (found : Bool) : core.result.Result Unit (ErrorCode × String) :=
  if found then .Ok () else .Err (.NoSuchSession, "")

def response (ch : Std.U32) : Except V2.ErrorCode Unit → Option opening.Connection
  | .ok () => some ⟨none⟩
  | .error .invalidRequest => some ⟨some (ch, .InvalidRequest)⟩
  | .error .engineMismatch => some ⟨some (ch, .EngineMismatch)⟩
  | .error .noSuchSession => some ⟨some (ch, .NoSuchSession)⟩
  | _ => none

theorem validate (r : Open) (ch : Std.U32) (found : Bool) (hello : Option String)
    (expected : String) (bound : expected.toByteArray.size ≤ Std.U32.max)
    (fits : ∀ e ∈ hello, e.toByteArray.size ≤ Std.U32.max) :
    ∃ c, opening.Connection.validate ⟨none⟩ ch r ⟨hello⟩ (toStr expected bound) (lookup found) none =
      ok (c, searched (input r)) ∧
      response ch (V2.Opening.validate (input r) found hello expected) = some c := by
  have check : ∀ (k : Bool → Result (opening.Connection × Option String)),
      (do let seen ← core.option.Option.as_deref alloc.string.String.Insts.CoreOpsDerefDerefStr hello
          let b ← core.cmp.PartialEq.ne.trait_default
            (core.option.Option.Insts.CoreCmpPartialEqOption
              (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) seen
            (some (toStr expected bound))
          k b) = k (decide (hello ≠ some expected)) := by
    intro k
    have success {A : Type} (x : Result A) (f : A → Result Bool) (v : Bool)
        (h : (x >>= f) = ok v) : (x >>= fun a => f a >>= k) = k v := by
      cases x <;> simp [bind_tc_eq] at h ⊢
      simp [h]
    exact success _ _ _ (engine hello expected bound fits)
  rcases r with ⟨session, readOnly, _|v, profile, resume⟩ <;> cases found
  all_goals
    try by_cases valid : V2.Size.valid ⟨v.cols.val, v.rows.val⟩
  all_goals
    simp [lookup, searched, alloc.string.String.Insts.CoreCloneClone.clone, opening.Connection.validate, size, input, V2.Opening.validate, opening.Writer.error,
      Sizing.checkSize, Sizing.validation, Sizing.dimensions, *, alloc.fmt.format, core.hint.must_use, core.fmt.rt.Argument.new_display,
      core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new, core.fmt.rt.Argument, core.fmt.Arguments]
  all_goals
    by_cases equal : hello = some expected <;> simp [equal, response]
theorem attached (t : opening.Task) (c : StreamCursor) (s : proto.message.Session) (n : Option Std.U64) :
    t.send_attached c s n = ok { t with cursor := c, packet := some (.Attached, t.channel, ⟨c.offset, c.marker, s.cols, s.rows, s, n⟩) } := by
  rfl

theorem permit (c : gate.Connection) (ch : Std.U32) (p : Open)
    (h : _root_.Admission.small (_root_.Admission.authority c.access).scope) :
    ∃ o, c.open_access ch (gated p) = ok o ∧
      match o with
      | .Err (k, e) => k = ch ∧
        authorize (_root_.Admission.authority c.access) (input p) = .error (_root_.Admission.error e)
      | .Ok q =>
        let req := {p with read_only := q.read_only}
        q = gated req ∧ authorize (_root_.Admission.authority c.access) (input p) = .ok (input req) := by
  obtain ⟨o, call, verdict⟩ := _root_.Admission.opening c ch (gated p) h
  refine ⟨o, call, ?_⟩
  cases o
  · obtain ⟨same, allowed⟩ := verdict
    exact ⟨same, by simp only [authorize, show (input p).session = (gated p).session from rfl,
      show (input p).readOnly = (gated p).read_only from rfl, allowed]; rfl⟩
  · obtain ⟨channel, denied⟩ := verdict
    exact ⟨channel, by simp only [authorize, show (input p).session = (gated p).session from rfl,
      show (input p).readOnly = (gated p).read_only from rfl, denied]; rfl⟩

abbrev cursor := StreamProof.cursor

end OpenProof

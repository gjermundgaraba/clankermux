import Viewport
import Proof
import V2.Size
open Aeneas Aeneas.Std Result entry entry.size
namespace Sizing

def dimensions (d : proto.message.Size) : V2.Size.Dimensions := ⟨d.cols.val, d.rows.val⟩

def policy : proto.message.SizePolicy → V2.Size.Policy
  | .Latest => .latest
  | .Smallest => .smallest
  | .Fixed => .fixed

def origin : Source → V2.Size.Source
  | .Resize => .resize
  | .Attachment id => .viewer id.val

def cells (d : proto.message.Cells) : V2.Size.Dimensions := ⟨d.cols.val, d.rows.val⟩

def viewer (a : Attachment) : V2.Size.Viewer := ⟨a.id.val, a.viewport.map cells⟩

def state (s : Session) (d : V2.Size.Dimensions) : V2.Size.State :=
  ⟨d, policy s.size_policy, s.attached.val.map viewer, s.size_owner.map UScalar.val⟩

def request (p : proto.message.ResizeParams) : V2.Size.Resize :=
  ⟨p.cols.map UScalar.val, p.rows.map UScalar.val, p.policy.map policy⟩

def profile (p : proto.message.Profile) : V2.Size.Profile :=
  ⟨p.fg, p.bg, p.cursor, p.scheme.map fun s => match s with
    | .Light => .light
    | .Dark => .dark⟩

def intent : proto.message.ViewportIntent → V2.Size.Intent
  | .Follow => .follow
  | .Claim => .claim

def report (r : proto.message.Viewport) : V2.Size.Report :=
  ⟨dimensions r.size, r.size.cell_width.map UScalar.val, r.size.cell_height.map UScalar.val, r.profile.map profile⟩

def pending (p : Pending) : V2.Size.Pending :=
  ⟨p.from.val, report p.report, p.recorded⟩

def validation (yes : Prop) [Decidable yes] :
    core.result.Result Unit (proto.message.ErrorCode × String) :=
  if yes then .Ok () else .Err (.InvalidRequest, "")

theorem checkSize (d : proto.message.Size) :
    check_size d = ok (validation (V2.Size.valid (dimensions d))) := by
  have hc : d.cols.val ≤ 65535 := by scalar_tac
  have hr : d.rows.val ≤ 65535 := by scalar_tac
  simp [check_size, validation, dimensions, V2.Size.valid, hc, hr,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into]
  split_ifs <;> scalar_tac

theorem checkResize (p : proto.message.ResizeParams) :
    validate p = ok (validation (request p).allowed) := by
  rcases p with ⟨_, c, r, pol⟩
  cases c <;> cases r <;> cases pol <;>
    simp [validate, request, V2.Size.Resize.allowed, validation,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into]
  all_goals split_ifs <;> scalar_tac

theorem explicitSize (p : proto.message.ResizeParams) (cur : proto.message.Size) :
    ∃ v, explicit p cur = ok v ∧
      v.map report = ((request p).explicit (dimensions cur)).map (fun d => ⟨d, none, none, none⟩) := by
  rcases p with ⟨_, c, r, pol⟩
  cases c <;> cases r <;>
    simp [explicit, V2.Size.Resize.explicit, request, dimensions, report,
      core.option.Option.unwrap_or, lift]

private theorem minSpec (xs : List proto.message.Cells) (o : Option Viewport.Pair)
    (h : Viewport.Minimum xs o) :
    V2.Size.smallest (xs.map cells) = o.map (fun p => ⟨p.1.val, p.2.val⟩) := by
  rcases o with _ | ⟨c, r⟩
  · exact (V2.Size.noReports _).mpr (by simp [show xs = [] from h])
  · obtain ⟨bounds, ⟨cv, cm, rfl⟩, ⟨rv, rm, rfl⟩⟩ := h
    apply (V2.Size.smallest_iff _ _).mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨cv, cm, rfl⟩, rfl⟩,
            List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rv, rm, rfl⟩, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact bounds a ha

private theorem reports (xs : List Attachment) :
    (xs.map viewer).filterMap V2.Size.Viewer.viewport = (xs.filterMap Attachment.viewport).map cells := by
  simp [List.filterMap_map, List.map_filterMap, Function.comp_def, viewer]

theorem eqID (x y : Std.U64) : x.val = y.val ↔ x = y :=
  ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩

theorem selection (s : Session) (current : proto.message.Size) (cols rows : Std.U16) (src : Source) :
    ∃ size owner, s.decide current cols rows src = ok (size, {s with size_owner := owner}) ∧
      state {s with size_owner := owner} ⟨size.1.val, size.2.val⟩ =
        (state s (dimensions current)).select (origin src) ⟨cols.val, rows.val⟩ := by
  obtain ⟨size, owner, run, result⟩ := Viewport.chooseSize s current cols rows src
  refine ⟨size, owner, run, ?_⟩
  cases src with
  | Resize =>
    obtain ⟨rfl, rfl⟩ := result
    rfl
  | Attachment id =>
    cases h : s.size_policy with
    | Fixed =>
      simp only [h] at result
      obtain ⟨rfl, rfl⟩ := result
      simp [origin, state, h, policy, V2.Size.State.select, V2.Size.State.target, dimensions]
    | Latest =>
      simp only [h] at result
      obtain ⟨rfl, rfl⟩ := result
      simp [origin, state, h, policy, V2.Size.State.select, Function.comp_def, viewer,
        apply_ite (Option.map _), eqID]
    | Smallest =>
      simp only [h] at result
      obtain ⟨rfl, o, hm, rfl⟩ := result
      simp only [state, origin, h, policy, V2.Size.State.select, V2.Size.State.target,
        reports, minSpec _ _ hm]
      cases o <;> rfl

private theorem orOption {α : Type} (a b : Option α) :
    core.option.Option.or a b = ok (a.or b) := by cases a <;> rfl

theorem coalesced (live : Live) (id : Std.U64) (r : proto.message.Viewport) (dirty : Bool) :
    ∃ p, queue live id r dirty false = ok (⟨some p, true⟩, !live.timer_running) ∧
      pending p = V2.Size.merge (live.pending.map pending) ⟨id.val, report r, dirty⟩ := by
  rcases live with ⟨p, timer⟩
  cases p <;> cases timer <;> cases dirty <;>
    simp [queue, core.option.Option.take, orOption, pending, report, dimensions, V2.Size.merge, Option.map_or]

theorem consume (live : Live) :
    wake live = ok (live.pending, ⟨none, false⟩) := by rfl

def before (s : Session) := state s (dimensions s.trace.current)

def proposed (s : Session) := state s
  ((s.trace.target.map dimensions).getD (dimensions s.trace.current))

def plain (p : Viewport.Pair) : proto.message.Size := ⟨p.1, p.2, none, none⟩

private theorem byPolicy (x y : proto.message.SizePolicy) (id : Option Std.U64) :
    Pair.Insts.CoreCmpPartialEqPair.ne
      proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (x, id) (y, none) = ok (decide (policy x ≠ policy y) || id.isSome) := by
  cases x <;> cases y <;> cases id <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.ne,
      core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy.eq, proto.message.SizePolicy.read_discriminant,
      policy]

private def policyTarget : proto.message.SizePolicy → Option Viewport.Pair → Option proto.message.Size
  | .Smallest, o => o.map plain
  | _, _ => none

theorem setPolicy (s : Session) (p : proto.message.SizePolicy)
    (fresh : s.trace.target = none) (clean : s.trace.touched = false) :
    ∃ changed out, s.set_policy p = ok (changed, out) ∧
      proposed out = (before s).setPolicy (policy p) ∧
      out.trace.target.map dimensions = ((before s).setPolicy (policy p)).target ∧
      (∀ t, out.trace.target = some t → t.cell_width = none ∧ t.cell_height = none) ∧
      changed = ((out.trace.target.isSome && s.trace.resized) ||
        decide ((before s).policy ≠ policy p) || (before s).owner.isSome) ∧
      out.trace.touched = changed ∧ out.body = s.body ∧ out.exited_at = s.exited_at := by
  obtain ⟨o, hs, hm⟩ := Viewport.smallest {s with size_policy := p, size_owner := none}
  have spec := minSpec _ _ hm
  simp only at spec
  let target := policyTarget p o
  let diff := decide (policy s.size_policy ≠ policy p) || s.size_owner.isSome
  let changed := target.isSome && s.trace.resized || diff
  let out := {s with size_policy := p, size_owner := none, trace := {s.trace with target, touched := changed}}
  refine ⟨changed, out, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  all_goals unfold out
  · simp only [Session.set_policy, hs, bind_ok]
    cases p <;> rcases o with _ | ⟨x, y⟩ <;>
      simp [Session.resize_to, Session.touch, fresh, byPolicy, changed,
        target, policyTarget, plain, clean, -Bool.or_eq_true] <;>
      split_ifs <;> simp_all [diff, -Bool.or_eq_true]
    all_goals first | (rw [← fresh, ← clean]) | (split_ifs <;> simp_all)
  · simp only [proposed, state, before, V2.Size.State.setPolicy, V2.Size.State.target, reports, spec]
    cases p <;> cases o <;> rfl
  · simp only [before, state, V2.Size.State.setPolicy, V2.Size.State.target, reports, spec]
    cases p <;> cases o <;> rfl
  · intro t ht
    cases p <;> cases o <;> simp [target, policyTarget] at ht
    subst t; exact ⟨rfl, rfl⟩
  · by_cases h : policy s.size_policy = policy p <;> simp [h, changed, diff, before, state]

theorem recordViewport (a : Option Attachment) (d : proto.message.Size) :
    let out := a.map fun v => { v with viewport := some ⟨d.cols, d.rows⟩ }
    entry.size.record a d = ok (decide (out.map viewer ≠ a.map viewer), out) := by
  rcases a with _ | ⟨id, _ | ⟨x, y⟩, _⟩ <;>
    simp [entry.size.record, viewer, cells, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      proto.message.Cells.Insts.CoreCmpPartialEqCells.eq]
  by_cases hx : x = d.cols <;> by_cases hy : y = d.rows <;> simp [hx, hy] <;> scalar_tac

def running (s : Session) : Bool :=
  match s.body with
  | .Live _ => s.exited_at.isNone
  | .Parked _ => false

theorem ownerEq (o : Option Std.U64) (id : Std.U64) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 o (some id) =
      ok (decide (o = some id)) := by
  cases o <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem dropOwner (o : Option Std.U64) (id : Std.U64) :
    (if o = some id then none else o).map UScalar.val =
      if o.map UScalar.val = some id.val then none else o.map UScalar.val := by
  cases o <;> simp [apply_ite (Option.map _), eqID]

private theorem retain (v : alloc.vec.Vec Attachment) (id : Std.U64) :
    ∃ rest, alloc.vec.Vec.retain alloc.alloc.Global
        Session.remove_attachment.closure.Insts.CoreOpsFunctionFnMutTupleShared1AttachmentBool v id =
          ok rest ∧ rest.val.map viewer = (v.val.map viewer).filter (fun a => a.id != id.val) := by
  have room : (v.val.filter fun a => a.id != id).length ≤ Std.Usize.max :=
    Nat.le_trans (List.length_filter_le _ _) v.slice.property
  refine ⟨.from _ room, ?_, ?_⟩
  · simp only [alloc.vec.Vec.retain, bind_tc_eq, bind_ok,
      Session.remove_attachment.closure.Insts.CoreOpsFunctionFnMutTupleShared1AttachmentBool.call_mut,
      filterOk]
    exact dite_eq_left room
  · have ne (x y : Std.U64) : (x.val != y.val) = (x != y) := by simp [bne, eqID]
    simp only [alloc.vec.Vec.from_val, List.filter_map, Function.comp_def, viewer, ne]

private theorem smallEq (p : proto.message.SizePolicy) :
    proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy.eq p .Smallest =
      ok (decide (policy p = .smallest)) := by
  cases p <;> simp [policy, proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy.eq,
    proto.message.SizePolicy.read_discriminant]

private theorem keepIf (id : Std.U64) (o : Option Std.U64) :
    (if o = some id then ok (none : Option Std.U64) else ok o) =
      ok (if o = some id then none else o) := by split <;> rfl

private theorem testRunning {α : Type} (s : Session) (k : Bool → Result α) :
    (do let r ← s.running; let b ← core.result.Result.is_ok r; k b) = k (running s) := by
  cases hb : s.body <;> cases he : s.exited_at <;>
    simp [Session.running, running, hb, he, core.result.Result.is_ok,
      core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]

theorem close (s : Session) (id : Std.U64) (fresh : s.trace.target = none) :
    ∃ out, s.remove_attachment id = ok out ∧
      proposed out = (before s).close id.val (running s) ∧
      out.trace.target.map dimensions =
        (if running s then ((before s).close id.val true).target else none) ∧
      (∀ t, out.trace.target = some t → t.cell_width = none ∧ t.cell_height = none) ∧ out.body = s.body ∧ out.exited_at = s.exited_at := by
  obtain ⟨rest, filter, projection⟩ := retain s.attached id
  let owner := if s.size_owner = some id then none else s.size_owner
  let after := {s with attached := rest, size_owner := owner}
  obtain ⟨o, hs, hm⟩ := Viewport.smallest after
  have spec := minSpec _ _ hm
  simp only [after] at spec
  let target := if running s then policyTarget s.size_policy o else none
  refine ⟨{after with trace := {s.trace with target}}, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [Session.remove_attachment, filter, bind_ok, ownerEq, smallEq,
      decide_eq_true_eq, keepIf, testRunning]
    have clear : {s.trace with target := none} = s.trace := by rw [← fresh]
    change _ = ok {after with trace := {s.trace with target}}
    unfold after owner at hs
    have same : running {s with attached := rest, size_owner := owner} = running s := rfl
    unfold owner at same
    simp only [same, hs]
    cases hr : running s <;> cases hp : s.size_policy <;>
      rcases o with _ | ⟨x, y⟩ <;>
      simp [hr, hp, target, after, owner, policyTarget, policy, Session.resize_to, plain, fresh, clear]
  · simp only [proposed, before, state, after, owner, dropOwner,
      V2.Size.State.close, V2.Size.State.target, ← projection, reports, spec]
    cases hr : running s <;> cases hp : s.size_policy <;> cases o <;> simp [target, hr, hp,
      policyTarget, plain, dimensions, policy]
  · simp only [before, state, V2.Size.State.close, V2.Size.State.target, ← projection, reports, spec, ite_true]
    cases hr : running s <;> cases hp : s.size_policy <;> cases o <;>
      simp [target, hr, hp, policyTarget, plain, dimensions, policy]
  · intro t ht
    cases hr : running s <;> cases hp : s.size_policy <;> cases o <;>
      simp [target, hr, hp, policyTarget, plain] at ht
    subst t; exact ⟨rfl, rfl⟩

theorem profileCopy (p : proto.message.Profile) :
    proto.message.Profile.Insts.CoreCloneClone.clone p = ok p := by
  rcases p with ⟨f, b, c, s⟩
  cases f <;> cases b <;> cases c <;> cases s <;>
    simp [proto.message.Profile.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone,
      alloc.string.String.Insts.CoreCloneClone.clone, proto.message.Scheme.Insts.CoreCloneClone.clone]

private theorem wasRecorded (o : Option Pending) :
    core.option.Option.is_some_and
      Session.apply_report.closure.Insts.CoreOpsFunctionFnOnceTuplePendingBool o () =
        ok (o.any Pending.recorded) := by
  cases o <;> simp [core.option.Option.is_some_and,
    Session.apply_report.closure.Insts.CoreOpsFunctionFnOnceTuplePendingBool.call_once]

private theorem different (x y : Option Std.U64) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) x y =
        ok (decide (x.map UScalar.val ≠ y.map UScalar.val)) := by
  cases x <;> cases y <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, eqID]

private def prepared (s : Session) (l : Live) (r : proto.message.Viewport) : Session :=
  { s with body := .Live {l with pending := none}
           trace := {s.trace with profile := r.profile.or s.trace.profile} }

private theorem applySteps (s : Session) (l : Live) (r : proto.message.Viewport) (src : Source)
    (live : s.body = .Live l) (active : s.exited_at = none) (fresh : s.trace.target = none) :
    s.apply_report r src = (do
      let first := prepared s l r
      let ((cols, rows), updated) ← first.decide s.trace.current r.size.cols r.size.rows src
      let (resized, out) ← updated.resize_to cols rows r.size.cell_width r.size.cell_height
      let changed := l.pending.any Pending.recorded || resized ||
        decide (s.size_owner.map UScalar.val ≠ out.size_owner.map UScalar.val)
      ok (changed, out)) := by
  simp only [Session.apply_report, live, core.option.Option.take, wasRecorded,
    bind_ok, active, core.option.Option.is_some, Session.size, prepared]
  cases pr : r.profile <;> cases src <;> cases h : s.size_policy <;>
    simp [Session.decide, core.slice.Slice.iter, alloc.vec.Vec.deref, core.bool.Bool.then_some, fresh, Session.set_profile, profileCopy, different, Session.resize_to, lift,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
      Session.apply_report.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut,
      Session.decide.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut]
  all_goals try congr 1; funext x
  all_goals try rcases x with ⟨_ | ⟨⟩, n, _⟩ <;> simp
  all_goals cases hd : l.pending.any Pending.recorded <;> cases hr : s.trace.resized <;> simp

theorem applyReport (s : Session) (l : Live) (r : proto.message.Viewport) (src : Source)
    (live : s.body = .Live l) (active : s.exited_at = none) (fresh : s.trace.target = none) :
    let selected := (before s).select (origin src) (dimensions r.size)
    ∃ changed out target, s.apply_report r src = ok (changed, out) ∧
      proposed out = selected ∧ out.body = .Live {l with pending := none} ∧
      out.trace.profile = r.profile.or s.trace.profile ∧
      out.trace.target = some target ∧ dimensions target = selected.current ∧
      target.cell_width = r.size.cell_width ∧ target.cell_height = r.size.cell_height ∧
      changed = (l.pending.any Pending.recorded || s.trace.resized ||
        decide ((before s).owner ≠ selected.owner)) := by
  intro selected
  rw [applySteps s l r src live active fresh]
  let first := prepared s l r
  obtain ⟨⟨cols, rows⟩, owner, run, h⟩ :=
    selection first s.trace.current r.size.cols r.size.rows src
  let t : proto.message.Size := ⟨cols, rows, r.size.cell_width, r.size.cell_height⟩
  have selectedEq : state {first with size_owner := owner} (dimensions t) = selected := h
  refine ⟨l.pending.any Pending.recorded || s.trace.resized ||
    decide (s.size_owner.map UScalar.val ≠ owner.map UScalar.val),
    {first with size_owner := owner, trace := {first.trace with target := some t}},
    t, ?_, selectedEq, rfl, rfl, rfl, congrArg V2.Size.State.current selectedEq, rfl, rfl, ?_⟩
  · have noTarget : (prepared s l r).trace.target = none := fresh
    simp [first] at run
    simp [run, first, Session.resize_to, noTarget, t, show (prepared s l r).trace.resized = s.trace.resized from rfl]
  · rw [← selectedEq]; rfl

theorem parked (s : Session) (p : Parked) (r : proto.message.Viewport) (src : Source)
    (body : s.body = .Parked p) : s.apply_report r src = ok (false, s) := by
  simp [Session.apply_report, body]

theorem exited (s : Session) (l : Live) (r : proto.message.Viewport) (src : Source)
    (live : s.body = .Live l) (ended : s.exited_at ≠ none) :
    s.apply_report r src =
      ok (l.pending.any Pending.recorded, {s with body := .Live {l with pending := none}}) := by
  cases h : s.exited_at
  · contradiction
  · simp [Session.apply_report, live, h, core.option.Option.take, wasRecorded,
      core.option.Option.is_some]

theorem recorded (s : V2.Size.State) (id : Std.U64) (d : entry.proto.message.Size)
    (a : Option Attachment) (left right : List V2.Size.Viewer)
    (rows : s.viewers = left ++ (a.map viewer).toList ++ right)
    (same : ∀ v ∈ a, v.id = id) (onlyId : id.val ∉ (left ++ right).map V2.Size.Viewer.id) :
    let next := s.record id.val (dimensions d)
    let updated := a.map fun v => {v with viewport := some ⟨d.cols, d.rows⟩}
    next.viewers = left ++ (updated.map viewer).toList ++ right ∧
      entry.size.record a d = ok (decide (next.viewers ≠ s.viewers), updated) := by
  intro next updated
  simp only [List.map_append, List.mem_append, not_or] at onlyId
  have absent (xs : List V2.Size.Viewer) (miss : id.val ∉ xs.map V2.Size.Viewer.id) :
      xs.map (fun a => if a.id = id.val then {a with viewport := some (dimensions d)} else a) = xs := by
    conv => rhs; rw [← List.map_id xs]
    apply List.map_congr_left
    intro a member
    exact ite_eq_right (fun eq => miss (List.mem_map.mpr ⟨a, member, eq⟩))
  have result : next.viewers = left ++ (updated.map viewer).toList ++ right := by
    simp only [next, V2.Size.State.record, rows, List.map_append, absent left onlyId.1, absent right onlyId.2]
    cases a with
    | none => rfl
    | some v => simp [updated, viewer, cells, dimensions, same v rfl]
  refine ⟨result, ?_⟩
  rw [recordViewport, result, rows]
  cases a <;> simp [updated]

theorem submitted (s : V2.Size.State) (l : Live) (id : Std.U64) (a : Option Attachment)
    (input : proto.message.Viewport) (left right : List V2.Size.Viewer)
    (found : s.viewers = left ++ (a.map viewer).toList ++ right)
    (matchId : ∀ v ∈ a, v.id = id)
    (unique : id.val ∉ (left ++ right).map V2.Size.Viewer.id) :
    let w := V2.Size.Window.mk s (l.pending.map pending) l.timer_running
    let (next, schedule) := w.submit id.val (report input)
    ∃ dirty updated p,
      entry.size.record a input.size = ok (dirty, updated) ∧
      queue l id input dirty false = ok (⟨some p, true⟩, schedule) ∧
      next = ⟨{s with viewers := left ++ (updated.map viewer).toList ++ right}, some (pending p), true⟩ := by
  intro w
  dsimp only
  obtain ⟨rows, stored⟩ := recorded s id input.size a left right found matchId unique
  let dirty := decide ((s.record id.val (dimensions input.size)).viewers ≠ s.viewers)
  obtain ⟨p, queued, merged⟩ := coalesced l id input dirty
  refine ⟨dirty, _, p, stored, queued, ?_⟩
  rw [merged, ← rows]
  rfl

theorem delayed (s : Session) (l : Live) (p : Pending) (h : l.pending = some p)
    (active : s.exited_at = none) (fresh : s.trace.target = none) :
    let w := V2.Size.Window.mk (before s) (l.pending.map pending) l.timer_running
    ∃ rest changed out,
      wake l = ok (some p, rest) ∧ rest.timer_running = false ∧
      ({s with body := .Live rest} : Session).apply_report p.report (.Attachment p.from) =
        ok (changed, out) ∧
      proposed out = (w.wake true).1.state ∧ out.body = .Live ⟨none, (w.wake true).1.armed⟩ ∧
      (changed || p.recorded) = (s.trace.resized ||
        decide (w.state.owner ≠ (w.wake true).1.state.owner) || p.recorded) := by
  intro w
  let rest : Live := ⟨none, false⟩
  obtain ⟨changed, out, _, run, chosen, body, _, _, _, _, _, dirty⟩ :=
    applyReport {s with body := .Live rest} rest p.report (.Attachment p.from) rfl active fresh
  refine ⟨rest, changed, out, by rw [consume, h], rfl, run, ?_, ?_, ?_⟩
  · simpa [w, h, pending, V2.Size.Window.wake, V2.Size.Window.apply] using! chosen
  · simpa [w, h, V2.Size.Window.wake, V2.Size.Window.apply] using body
  · rw [dirty]
    simp [w, h, pending, V2.Size.Window.wake, V2.Size.Window.apply,
      rest, before, origin, report, state]
    grind

end Sizing

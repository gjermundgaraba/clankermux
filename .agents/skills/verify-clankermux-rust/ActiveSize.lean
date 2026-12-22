import Size

open Aeneas Aeneas.Std Result entry entry.size

namespace ActiveSize

def writers (xs : List Attachment) : List Nat :=
  (xs.filter fun a => !a.read_only).map fun a => a.id.val

private theorem scan (test : Nat → Nat → Bool) (xs : List Attachment) (id : Std.U64) (start : Nat) :
    ∃ n, seekSlice (fun (c : Std.U64) a =>
      ok (if test a.id.val c.val && !a.read_only then some () else none, c)) xs start id =
      ok ((if (writers xs).any (test · id.val) then some () else none), n, id) := by
  induction xs generalizing start with
  | nil => exact ⟨start, rfl⟩
  | cons a xs ih =>
    obtain ⟨n, next⟩ := ih (start + 1)
    cases ro : a.read_only <;> cases hit : test a.id.val id.val
    · exact ⟨n, by simpa [seekSlice, ro, hit, writers] using next⟩
    · exact ⟨start + 1, by simp [seekSlice, ro, hit, writers]⟩
    all_goals exact ⟨n, by simpa [seekSlice, ro, hit, writers] using next⟩

open core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (any)

private theorem current (s : Session) (id : Std.U64) :
    ∃ it, any Session.report_action.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool
      ⟨alloc.vec.Vec.deref s.attached, 0⟩ id = ok (decide (id.val ∈ writers s.attached.val), it) := by
  obtain ⟨n, got⟩ := scan (· == ·) s.attached.val id 0
  have step (c : Std.U64) (a : Attachment) :
      (do let (yes, c') ← Session.report_action.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut c a
          ok (if yes then some () else none, c')) =
        ok (if a.id.val == c.val && !a.read_only then some () else none, c) := by
    by_cases h : a.id = c <;> simp [Session.report_action.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut, Sizing.eqID, h]
  refine ⟨⟨alloc.vec.Vec.deref s.attached, n⟩, ?_⟩
  simp only [any, step, alloc.vec.Vec.deref, Slice.from_val, List.drop_zero, got, bind_ok]
  split <;> simp_all

private theorem owner (s : Session) (id : Std.U64) :
    s.eligible id = ok (s.size_owner.map UScalar.val == some id.val ||
      (s.size_owner.isNone && (writers s.attached.val).all (· == id.val))) := by
  cases h : s.size_owner with
  | some v => simp [Session.eligible, h]; apply Bool.eq_iff_iff.mpr; simp [Sizing.eqID]
  | none =>
    obtain ⟨n, got⟩ := scan (· != ·) s.attached.val id 0
    have step (c : Std.U64) (a : Attachment) :
        (do let (yes, c') ← Session.eligible.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut c a
            ok (if yes then some () else none, c')) =
          ok (if a.id.val != c.val && !a.read_only then some () else none, c) := by
      by_cases e : a.id = c <;> simp [Session.eligible.closure.Insts.CoreOpsFunctionFnMutTupleShared0AttachmentBool.call_mut, Sizing.eqID, e]
    simp only [Session.eligible, h, core.slice.Slice.iter, alloc.vec.Vec.deref, any, step,
      Slice.from_val, List.drop_zero, bind_ok, got]
    split <;> simp_all; assumption

def action : V2.Size.Decision → ReportAction
  | .ignore => .Ignore
  | .delay => .Coalesce
  | .immediate => .Apply

def plan (s : Session) (id : Std.U64) (intent : Option proto.message.ViewportIntent) :=
  let live := match s.body with | .Live l => some l | _ => none
  V2.Size.decideReport (Sizing.policy s.size_policy) (writers s.attached.val)
    (s.size_owner.map UScalar.val) ((live.bind (·.pending)).map (·.from.val)) live.isSome id.val
    (intent.map Sizing.intent)

private theorem policy (p : proto.message.SizePolicy) :
    core.cmp.PartialEq.ne.trait_default proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy
      p .Latest = ok (decide (Sizing.policy p ≠ .latest)) := by
  cases p <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    proto.message.SizePolicy.Insts.CoreCmpPartialEqSizePolicy.eq, proto.message.SizePolicy.read_discriminant,
    Sizing.policy]

theorem reportAction (s : Session) (id : Std.U64) (intent : Option proto.message.ViewportIntent) :
    s.report_action id intent = ok (action (plan s id intent)) := by
  obtain ⟨it, member⟩ := current s id
  rcases intent with _ | _ | _
  · rfl
  all_goals simp only [Session.report_action, core.slice.Slice.iter, bind_ok, member,
    policy, owner, plan, V2.Size.decideReport, Sizing.intent, Option.map_some, decide_eq_true_eq]
  all_goals by_cases h : id.val ∈ writers s.attached.val <;> by_cases p : Sizing.policy s.size_policy = .latest <;>
    simp [h, p, action]
  cases body : s.body with
  | Parked => simp [Session.live, body, core.option.Option.is_some_and]
  | Live l =>
    cases pend : l.pending <;> simp [Session.live, body, core.option.Option.is_some_and,
      Session.report_action.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0LiveBool.call_once,
      Session.report_action.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PendingBool.call_once,
      entry.core.option.Option.as_ref, core.option.Option.is_none_or, statuscheck.core.option.Option.is_none_or,
      pend, V2.Size.mayFollow, Sizing.eqID] <;> grind

end ActiveSize

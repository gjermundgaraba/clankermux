import Restore.Fields
import ProgramProof
import Proof

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore
noncomputable section
set_option maxHeartbeats 1800000

abbrev Inputs := alloc.vec.Vec restoring.proto.message.StatusRecord
abbrev Publish := installed.Session × Bool → Result restoring.proto.message.Session

def incoming (s : restoring.proto.message.Session) : Inputs :=
  s.program_status.getD (alloc.vec.Vec.new _)

theorem normalized (s : restoring.proto.message.Session) :
    core.option.Option.unwrap_or_default (alloc.vec.Vec.Insts.CoreDefaultDefault restoring.proto.message.StatusRecord)
        s.program_status = ok (incoming s) ∧
    (incoming s).val.map record = (session s).programStatus.getD [] := by
  unfold incoming session
  cases s.program_status <;> exact ⟨rfl, rfl⟩

def callback {X Y : Type} : core.ops.function.FnOnce (X → Result Y) X Y :=
  ⟨fun f => f⟩

def fresh (cfg : Config) : Registry := ⟨cfg, alloc.vec.Vec.new _⟩

def calls (r : Registry) (id : String) (s : installed.Session) (dropped : alloc.vec.Vec String) :
    Result Registry := do
  let next ← r.insert id (.Standalone s)
  let empty ← dropped.is_empty
  if empty then ok next else next.emit (.ProgramStatusRemoved id dropped .Restore)

theorem admission (cfg : Config) (id : String) (s : installed.Session)
    (dropped : alloc.vec.Vec String) :
    ∃ r, calls (fresh cfg) id s dropped = ok r ∧ r.config = cfg ∧
      r.actions.val = .Insert id (.Standalone s) ::
        if dropped.val.isEmpty then [] else [.Emit (.ProgramStatusRemoved id dropped .Restore)] := by
  obtain ⟨v, ins, first⟩ := ProgramProof.push (fresh cfg).actions (.Insert id (.Standalone s)) (by
    simp [fresh]; scalar_tac)
  obtain ⟨w, emit, second⟩ := ProgramProof.push v (.Emit (.ProgramStatusRemoved id dropped .Restore)) (by
    simp [first, fresh]; scalar_tac)
  cases eq : dropped.val <;>
    simp [calls, Registry.insert, Registry.emit, alloc.vec.Vec.is_empty, ins, emit, second,
      first, eq, alloc.vec.Vec.length, fresh] at *

def corresponding (fr : Inputs → Result records.Loaded) (fc : Commands → Result Commands)
    (s : park.Loaded) (p : Post) :=
  ∃ r c, fr (incoming s.file.session) = ok r ∧ fc s.file.commands = ok c ∧ post r c = p

def projects (publish : Publish) (i : Image) (v : V2.Session) :=
  ∀ t, image t = some i → ∃ raw, publish (t, false) = ok raw ∧ session raw = v

def effect (r : Result Registry) (cfg : Config) (trace : List V2.Restore.Action) :=
  ∃ after, r = ok after ∧ after.config = cfg ∧ after.actions.val.map action = trace.map some

private theorem cap (i : Std.U64) :
    ∃ j, restoring.proto.limits.cap i = ok j ∧ j.val = min i.val Std.Usize.max :=
  markerCap i

private theorem project (s : installed.Session) (a : installed.Announced) (i : Image)
    (agree : image s = some i) :
    image {s with announced := a} = some {i with announced := announcement a} := by
  unfold image at *
  cases eq : s.body <;> simp [eq] at agree ⊢
  subst i
  simp [terminal, eq]

private theorem finish (cfg : Config) (s : park.Loaded) (pub : Publish)
    (r : records.Loaded) (c : Commands) (v : V2.Session) (t : installed.Session)
    (pre : image t = some (beforeAnnouncement (saved s) (limits cfg.limits) (post r c)))
    (view : projects pub (beforeAnnouncement (saved s) (limits cfg.limits) (post r c)) v) :
    effect (do
      let raw ← pub (t, false)
      let a ← installed.announced raw
      calls (fresh cfg) s.file.session.id {t with announced := a} r.dropped)
      cfg (actions (saved s) (limits cfg.limits) (post r c) v) := by
  obtain ⟨raw, call, rfl⟩ := view t pre
  obtain ⟨a, ann, av⟩ := announced raw
  obtain ⟨after, admit, same, trace⟩ := admission cfg s.file.session.id {t with announced := a} r.dropped
  simp only [call, ann, bind_ok]
  refine ⟨after, admit, same, ?_⟩
  rw [trace]
  have final : image {t with announced := a} =
      some (install (saved s) (limits cfg.limits) (post r c) (session raw)) := by
    rw [project _ _ _ pre, av]
    rfl
  simp only [List.map_cons, action, final, Option.map_some, actions]
  cases h : r.dropped.val.isEmpty <;> simp [post, h, action, saved, session, V2.Program.removed]

theorem transfer (s : park.Loaded) (cfg : Config)
    (fr : Inputs → Result records.Loaded) (fc : Commands → Result Commands)
    (pub : Publish) (p : Post) (v : V2.Session)
    (loaded : corresponding fr fc s p)
    (view : projects pub (beforeAnnouncement (saved s) (limits cfg.limits) p) v) :
    effect (Registry.restore callback callback callback (fresh cfg) s fr fc pub)
      cfg (actions (saved s) (limits cfg.limits) p v) := by
  obtain ⟨r, c, lr, lc, rfl⟩ := loaded
  obtain ⟨te, ht, t⟩ := cap cfg.limits.text
  obtain ⟨re, hr, u⟩ := cap cfg.limits.records
  obtain ⟨co, hc, w⟩ := cap cfg.limits.commands
  simp only [Registry.restore, callback, (normalized s.file.session).1, bind_ok, lr, lc,
    alloc.string.String.Insts.CoreCloneClone.clone, installed.Session.blank,
    alloc.string.String.new, Notify.new, Arc.new, fresh, ht, hr, hc,
    Records.Insts.CoreDefaultDefault.default, Commands.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, installed.Announced.Insts.CoreDefaultDefault.default,
    alloc.string.String.Insts.CoreDefaultDefault.default, Arc.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, Mutex.new]
  refine finish cfg s pub r c v _ ?_ view
  simp [image, terminal, resident, beforeAnnouncement, saved, session, announcement, limits, t, u, w, post,
    clean, UScalar.ofNatCore_val_eq]

theorem installedState (s : installed.Session) (i : Image) (hi : image s = some i) :
    ((do let x ← s.status; ok (status x)) = ok i.terminal.status) ∧
    s.gone = ok i.terminal.gone ∧ timer s = ok i.terminal.running := by
  have ht : i.terminal = terminal s := by
    unfold image at hi
    split at hi
    · contradiction
    · cases hi; rfl
  rw [ht]
  exact lifecycle s

private theorem steps {A : Type} (f : core.ops.function.FnMut A park.Loaded Unit)
    (step : A → park.Loaded → A) (total : ∀ a x, f.call_mut a x = ok ((), step a x))
    (xs : List park.Loaded) (it : alloc.vec.into_iter.IntoIter park.Loaded)
    (contents : it.val = xs) (a : A) :
    startup_loop f it a = ok (xs.foldl step a) := by
  unfold startup_loop
  induction xs generalizing it a with
  | nil =>
    have empty : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
    rw [loop.eq_def]
    dsimp only
    rw [startup_loop.body, empty]
    simp [List.foldl_nil]
  | cons x xs ih =>
    have next : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧
        it'.val = xs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
      exact ⟨_, rfl, by simp⟩
    obtain ⟨it', go, tail⟩ := next
    rw [loop.eq_def]
    dsimp only
    rw [startup_loop.body, go]
    simp [total]
    exact ih it' tail (step a x)

theorem startupOrder {A : Type} (f : core.ops.function.FnMut A park.Loaded Unit)
    (step : A → park.Loaded → A) (total : ∀ a x, f.call_mut a x = ok ((), step a x))
    (xs : alloc.vec.Vec park.Loaded) (a : A) :
    startup f a xs = ok (xs.val.foldl step a) := by
  unfold startup alloc.vec.IntoIteratorVec.into_iter
  erw [bind_ok]
  exact steps f step total xs.val xs rfl a

theorem observed (result : Result Registry) (cfg : Config)
    (s : Saved) (p : Post) (v : V2.Session)
    (proof : effect result cfg (actions s (limits cfg.limits) p v)) :
    ∃ after t rest, result = ok after ∧
      after.actions.val = .Insert s.session.id (.Standalone t) :: rest ∧
      image t = some (install s (limits cfg.limits) p v) ∧
      timer t = ok false ∧
      (do let x ← t.status; ok (status x)) =
        ok (if s.session.exitedAt.isSome then .exited else .restored) ∧
      t.gone = ok (s.session.onExit == .remove && s.session.exitedAt.isSome) := by
  obtain ⟨after, run, _, trace⟩ := proof
  cases eq : after.actions.val with
  | nil => simp [eq, actions] at trace
  | cons a rest =>
    rw [eq, actions, List.map_cons, List.map_cons, List.cons.injEq] at trace
    have first := trace.1
    cases a with
    | Emit e =>
      cases e <;> simp [action] at first
      rename_i reason
      cases reason <;> simp at first
    | Insert id entry =>
      cases entry with
      | Standalone t =>
        unfold action at first
        cases hi : image t with
        | none => simp [hi] at first
        | some i =>
          simp [hi] at first
          obtain ⟨rfl, rfl⟩ := first
          have core := installedState t _ hi
          rw [noTimer, V2.Restore.status] at core
          refine ⟨after, t, rest, run, eq, hi, core.2.2, core.1, ?_⟩
          rw [core.2.1]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [V2.Restore.gone]
          simp

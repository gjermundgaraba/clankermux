import PagesLoop
import Subscription

open Aeneas Aeneas.Std Result entry pages
open Registry.page_of
namespace Pages

abbrev Row := String × runner.Entry

def terminal : runner.Entry → Option Session
  | .Standalone s => some s
  | .Command t => t

def row (r : Row) : String × V2.Pages.Entry :=
  (r.1, match r.2 with
    | .Standalone s => .standalone (full s)
    | .Command (some s) => .interactive (full s)
    | .Command none => .pipe)

def rows (s : State) := s.sessions.val.map row

def eligible (s : State) (after : Option String) :=
  s.sessions.val.filter fun r => V2.Pages.later after r.1

def visible (rs : List Row) := rs.filterMap (fun r => terminal r.2)

def ValidRows (s : State) := ∀ t ∈ visible s.sessions.val, Valid t

theorem terminalView (e : runner.Entry) :
    e.terminal = ok (terminal e) ∧
    V2.Pages.terminal (row ("", e)).2 = (terminal e).map full := by
  rcases e with _ | (_|_) <;> exact ⟨rfl, rfl⟩

theorem candidates (s : State) (after : Option String) :
    V2.Pages.candidates (rows s) after = (visible (eligible s after)).map listed := by
  simp only [rows, V2.Pages.candidates, eligible, visible, List.filter_map]
  induction s.sessions.val with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨id, _ | (_|_)⟩ <;>
      cases test : V2.Pages.later after id <;>
      simp [row, test, terminal, V2.Pages.terminal, listed] at ih ⊢ <;> exact ih

open closure_1.Insts

private noncomputable abbrev choose :=
  CoreOpsFunctionFnMutTuplePairShared0StringShared1EntryOptionGuardSession

private theorem collectRows (rs : List Row) :
    pages.collect choose rs () = ok (visible rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [pages.collect]
    rcases r with ⟨id, _ | (_|_)⟩ <;>
      simp [choose, CoreOpsFunctionFnMutTuplePairShared0StringShared1EntryOptionGuardSession.call_mut,
        runner.Entry.terminal, entry.core.option.Option.as_ref, core.option.OptionShared0T.cloned,
        GuardSession.Insts.CoreCloneClone.clone, visible, terminal] at ih ⊢ <;> simp [ih]

private theorem selection (s : State) (after : Option String) :
    let xs := visible (eligible s after)
    ∃ cap : xs.length ≤ Std.Usize.max,
      (do
        let b ← core.option.Option.map_or
          closure.Insts.CoreOpsFunctionFnOnceTupleStringBoundString after
          entry.core.ops.range.Bound.Unbounded ()
        let range ← Index.range s.sessions (b, .Unbounded)
        let picked ← Range.filter_map choose range ()
        alloc.vec.IntoIteratorVec.into_iter picked) = ok (iterator xs cap) := by
  have cap : (visible (eligible s after)).length ≤ Std.Usize.max :=
    (List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans s.sessions.property)
  refine ⟨cap, ?_⟩
  cases after <;>
    simp [core.option.Option.map_or, closure.Insts.CoreOpsFunctionFnOnceTupleStringBoundString.call_once,
      Index.range, Range.filter_map, collectRows, alloc.vec.IntoIteratorVec.into_iter, iterator,
      eligible, V2.Pages.later] at cap ⊢ <;> simp [cap]

def model (size : V2.Session → Nat) (r : Registry) (after : Option String) :=
  V2.Pages.list size (min r.config.limits.page.val Std.Usize.max)
    (min r.config.limits.max_frame.val Std.Usize.max - 4096) (rows r.state) after

def page (p : proto.message.Page) : V2.Pages.Page := ⟨p.sessions.val.map project, p.next⟩

open closure_2.Insts closure_2.closure.Insts

private theorem finish (out : Output) (more : Bool) :
    (do
      let q ← core.bool.Bool.then CoreOpsFunctionFnOnceTupleOptionString more out
      let next ← core.option.OptionOption.flatten q
      ok (⟨out, next⟩ : proto.message.Page)) =
        ok ⟨out, (V2.Pages.finish (out.val.map project) more).next⟩ := by
  cases more <;> simp [V2.Pages.finish, core.bool.Bool.then, core.option.OptionOption.flatten,
    CoreOpsFunctionFnOnceTupleOptionString.call_once, alloc.vec.Vec.deref, core.slice.Slice.last,
    core.option.Option.map, CoreOpsFunctionFnOnceTupleShared1SessionString.call_once]
  cases out.val.getLast? <;> simp [alloc.string.String.Insts.CoreCloneClone.clone, project]

structure Ready (size : V2.Session → Nat) (r : Registry) (after : Option String) : Prop where
  valid : ValidRows r.state
  encoded : ∀ s, (r.codec s).length = size (project s)
  room : V2.Pages.charge size (V2.Pages.candidates (rows r.state) after) ≤ Std.Usize.max

theorem pageOf {size r after} (h : Ready size r after) :
    ∃ p, Registry.page_of r r.state after = ok p ∧ page p = model size r after := by
  obtain ⟨count, hc, c⟩ := markerCap r.config.limits.page
  obtain ⟨limit, hl, l⟩ := markerCap r.config.limits.max_frame
  let b := core.num.Usize.saturating_sub limit PAGE_MARGIN
  have bv : b.val = min r.config.limits.max_frame.val Std.Usize.max - 4096 := by
    simp [b, PAGE_MARGIN, core.num.Usize.saturating_sub, satVal, l]
  obtain ⟨cap, sel⟩ := selection r.state after
  have good : ∀ t ∈ visible (eligible r.state after), Valid t := by
    intro t m
    apply h.valid
    obtain ⟨a, mem, eq⟩ := List.mem_filterMap.mp m
    exact List.mem_filterMap.mpr ⟨a, (List.mem_filter.mp mem).1, eq⟩
  have room := h.room
  rw [candidates] at room
  obtain ⟨out, more, run, result⟩ := loopPage size r.codec h.encoded count b _
    good cap (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [V2.Pages.charge]) (by simpa using room)
  let ns := (V2.Pages.finish (out.val.map project) more).next
  refine ⟨⟨out, ns⟩, ?_, ?_⟩
  · simp only [Registry.page_of, hc, hl, lift, bind_ok]
    obtain ⟨lo, low, h⟩ := success.mp sel
    obtain ⟨rng, rg, h⟩ := success.mp h
    obtain ⟨picked, mapped, iter⟩ := success.mp h
    exact success.mpr ⟨_, low, success.mpr ⟨_, rg, success.mpr ⟨_, mapped,
      success.mpr ⟨_, iter, success.mpr ⟨_, run, finish out more⟩⟩⟩⟩⟩
  · simp only [model, V2.Pages.list, candidates, ← c, ← bv]
    simpa [page, ns, V2.Pages.finish] using result

end Pages

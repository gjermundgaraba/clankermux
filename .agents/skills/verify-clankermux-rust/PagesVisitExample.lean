import PagesVisit
import PagesExample

open Aeneas Aeneas.Std Result
namespace Pages.Visit.Example

def terminals : Terminals := fun handle =>
  if handle.val = 1 then (Pages.Example.parked "a", 7#u64)
  else if handle.val = 3 then (Pages.Example.parked "c", 5#u64)
  else (Pages.Example.parked "d", 9#u64)

def early : order.Slot := ⟨1#u64, 0#u64, none⟩
def chosen : order.Slot := ⟨3#u64, 2#u64, none⟩
def pending : order.Slot := ⟨4#u64, 0#u64, none⟩

def table : Table :=
  [("a", .Standalone early), ("b", .Command none), ("c", .Command (some chosen)),
    ("d", .Standalone pending)]

def start : visit.Page := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, false⟩

theorem ready : Valid (Pages.Example.parked "c") ∧ Valid (Pages.Example.parked "d") := by
  constructor <;> constructor
  all_goals first
    | (intro l e; contradiction)
    | (change 3 ≤ Std.U32.max; scalar_tac)
    | (change 1 ≤ Std.U32.max; scalar_tac)
    | (change 9 ≤ Std.U64.max; scalar_tac)

theorem writeback (count budget : Std.Usize)
    (stop : (count = 1#usize ∧ budget = 100#usize) ∨ (count = 3#usize ∧ budget = 2#usize)) :
    ∃ row b u,
      project row = listed (Pages.Example.parked "c") ∧
      traverse terminals (fun _ => [0#u8]) count budget (some "a") table start =
        ok (⟨.from [row] (by simp; scalar_tac), b, u, true⟩,
          [("a", .Standalone early), ("b", .Command none),
            ("c", .Command (some ⟨3#u64, 2#u64, some (5#u64, row)⟩)),
            ("d", .Standalone pending)]) := by
  obtain ⟨row, taken, view⟩ := session _ ready.1 false
  obtain ⟨other, rejected, _⟩ := session _ ready.2 false
  have positive : 0 < Std.Usize.max := by scalar_tac
  have fits : [row].length ≤ Std.Usize.max := by simp; scalar_tac
  have pushed : (alloc.vec.Vec.new Item).push row = ok (.from [row] fits) := by
    obtain ⟨out, call, grown⟩ := specResult ((alloc.vec.Vec.new Item).push_spec row (by simp; scalar_tac))
    rw [call]
    congr 1
    apply alloc.vec.Vec.ext
    simpa using grown
  have add (x y z : Std.Usize) (small : x.val + y.val = z.val) : x + y = ok z := by
    obtain ⟨n, call, value⟩ := specResult (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
    rw [call]
    congr 1
    exact UScalar.eq_of_val_eq (by omega)
  have unit : ∀ bound, Std.Usize.ofNatCore 1 bound = 1#usize := fun _ => rfl
  have first := add 1#usize 1#usize 2#usize rfl
  have total := add 0#usize 2#usize 2#usize rfl
  have both := add 2#usize 2#usize 4#usize rfl
  have later : V2.Pages.later (some "a") "a" = false := by decide
  have next : V2.Pages.later (some "a") "b" = true := by decide
  rcases stop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [traverse, walk, later, next, table, visit.visit, visit.runner.VisitEntry.slot_mut,
      visit.core.option.Option.as_mut, start, visit.Slot.lock, terminals, chosen, pending,
      core.option.Option.unwrap, ofOption, visit.Locked.to_proto, taken, rejected,
      alloc.vec.Vec.clear, visit.serde_json.to_writer, entry.pages.serde_json.to_writer,
      core.option.Option.expect, alloc.vec.Vec.is_empty, visit.Slot.observe, observe, observed]
  all_goals
    refine ⟨row, view, .from [0#u8] (by change 1 ≤ Std.Usize.max; scalar_tac), ?_⟩
    simp [positive, pushed, unit, first, total, both]

theorem sampled :
    let rows := table.take 3
    ∃ count budget out b u more updated,
      traverse terminals Pages.Example.sample.codec count budget none rows start =
        ok (⟨out, b, u, more⟩, updated) ∧
      out.val.map project = [listed (Pages.Example.parked "a")] ∧
      ∀ id, Returned terminals rows updated out.val id := by
  intro rows
  have order : rows.Pairwise fun x y => x.1 < y.1 := by decide
  have keyed : Keyed terminals rows := by
    intro x member s present
    simp only [rows, table, List.take, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [slot] at present <;> subst s <;> rfl
  obtain ⟨count, budget, out, b, u, more, updated, _, _, walked, called, each⟩ :=
    returned Pages.Example.ready terminals rows rfl order keyed
  obtain ⟨p, sent, view, _⟩ := Pages.Example.pageCut
  refine ⟨count, budget, out, b, u, more, updated, walked, ?_, each⟩
  simp [entry.pages.dispatch, entry.pages.Registry.reply_page, entry.pages.Guard.lock,
    core.option.Option.unwrap, ofOption, called, entry.pages.Writer.reply_page,
    alloc.collections.vec_deque.VecDeque.push_back, Pages.trace] at sent
  subst p
  exact congrArg V2.Pages.Page.sessions view

theorem level :
    observed ⟨3#u64, 5#u64, none⟩ 5#u64 = fun _ => (⟨3#u64, 5#u64, none⟩ : order.Slot) := by
  funext row
  simp [observed]

end Pages.Visit.Example

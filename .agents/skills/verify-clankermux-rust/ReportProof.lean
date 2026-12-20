import Proof
import V2.Report
import RemovalProof

open Aeneas Aeneas.Std Result statuscheck statuscheck.proto.message ghostty_vt ProgramProof

namespace ReportProof

theorem initial (limits : statuscheck.proto.limits.Limits) :
    ∃ n, statuscheck.initial limits = ok (⟨[], 0#u64⟩, n) ∧
      n.val = V2.cap limits.records.val Std.Usize.max := by
  obtain ⟨n, cap, value⟩ := capV2 limits.records
  change statuscheck.proto.limits.cap limits.records = ok n at cap
  refine ⟨n, ?_, value⟩
  simp [statuscheck.initial, Records.Insts.CoreDefaultDefault.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, cap]
  rfl

def viewState : ProgramStatusState → Option ProgramState
  | .Idle => some .Idle
  | .Working => some .Working
  | .Done => some .Done
  | .Blocked => some .Blocked
  | .Error => some .Error
  | .Clear => none

def kind : ProgramStatusKind → Option String
  | .None => none
  | .Permission => some "permission"
  | .Question => some "question"
  | .Auth => some "auth"

def project (r : ProgramStatus) : V2.Program.Report :=
  ⟨r.id, (viewState r.state).map state, kind r.kind, r.app, r.title, r.message, r.progress.map (·.val)⟩

theorem projection (r : ProgramStatus) :
    project r = {
      id := r.id
      state := match r.state with
        | .Idle => some .idle
        | .Working => some .working
        | .Done => some .done
        | .Blocked => some .blocked
        | .Error => some .error
        | .Clear => none
      kind := match r.kind with
        | .None => none
        | .Permission => some "permission"
        | .Question => some "question"
        | .Auth => some "auth"
      app := r.app
      title := r.title
      message := r.message
      progress := r.progress.map (·.val) } := by
  rcases r with ⟨s, k, progress, id, app, title, message⟩
  cases s <;> cases k <;> rfl

def updated (r : ProgramStatus) (v : ProgramState) (now : String) : StatusRecord :=
  ⟨r.id, v, kind r.kind, V2.Program.field r.app, V2.Program.field r.title,
    V2.Program.field r.message, r.progress, now,
    if V2.Program.ackable (state v) then some false else none⟩

private theorem marked (r : ProgramStatus) (v : ProgramState) (now : String) :
    V2.Program.hasMark (record (updated r v now)) := by
  cases v <;> rfl

private theorem allowed (v : ProgramState) :
    ProgramState.can_ack v = ok (V2.Program.ackable (state v)) := by
  simp only [ProgramState.can_ack, core.slice.Slice.contains, ProgramState.ACKABLE]
  have vals : ProgramState.ACKABLE.val = [.Done, .Error] := by
    simp [ProgramState.ACKABLE]
  unfold ProgramState.ACKABLE at vals
  rw [vals]
  cases v <;> simp [ProgramState.Insts.CoreCmpPartialEqProgramState.eq, ProgramState.read_discriminant, state, V2.Program.ackable, pure]

private theorem field (s : String) : statuscheck.text s = ok (V2.Program.field s) := by
  cases h : s.isEmpty <;> simp [statuscheck.text, V2.Program.field, alloc.string.String.is_empty,
    core.bool.Bool.then_some, h]

private theorem copied (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
      Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s h) = ok s := stringCopy s h

open alloc.collections.btree.map

theorem existing (rows : Rows) (keyed : Keyed rows) (id : String) :
    BTreeMap.contains_key alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket String)
      alloc.string.String.Insts.CoreCmpOrd alloc.string.String.Insts.CoreCmpOrd rows id =
      ok ((rows.map row).any (·.record.id == id)) := by
  unfold BTreeMap.contains_key
  induction rows with
  | nil => simp [BTreeMap.get]
  | cons x xs ih =>
    obtain ⟨key, r, i⟩ := x
    obtain ⟨same, keys⟩ := List.forall_mem_cons.mp keyed
    change key = r.id at same
    subst key
    simp only [List.map_cons, List.any_cons, show (row (r.id,r,i)).record.id = r.id from rfl]
    rw [BTreeMap.get]
    simp only [core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, alloc.string.String.Insts.CoreCmpOrd,
      alloc.string.String.Insts.CoreCmpOrd.cmp, bind_ok] at *
    by_cases h : r.id = id
    · subst id; simp
    · have ne : compare r.id id ≠ .eq := fun eq => h (_root_.Std.LawfulEqOrd.eq_of_compare eq)
      simpa [h, ne, show (r.id == id) = false by simpa using h] using ih keys

private theorem distinct (rows : Rows) (k : Keyed rows)
    (order : V2.Program.Ordered (rows.map row)) : RemovalProof.Unique rows := by
  have joined : rows.map Prod.fst = (rows.map row).map (·.record.id) := by
    rw [List.map_map]
    exact List.map_congr_left k
  unfold RemovalProof.Unique
  rw [joined, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact order.imp fun h => _root_.Std.ne_of_lt h

def changes : Change → List V2.StatusChange
  | .Cleared ids => V2.Program.removed ids.val .clear
  | .Set r victim => .changed (record r) .report ::
      V2.Program.removed victim.toList .evicted

theorem update (s : Records) (report : ProgramStatus) (max : Std.Usize)
    (now : String) (fits : now.toByteArray.size ≤ Std.U32.max)
    (k : Keyed s.by_id) (m : Marked s.by_id) (order : V2.Program.Ordered (table s).rows)
    (room : s.by_id.length < Std.Usize.max) (tick : s.tick.val < Std.U64.max) :
    ∃ c next, Records.apply s report max (toStr now fits) = ok (c, next) ∧
      (changes c, table next) = V2.Program.applyReport (table s) max.val (project report) now ∧
      Keyed next.by_id ∧ Marked next.by_id := by
  cases selected : viewState report.state with
  | none =>
    obtain ⟨ids, next, run, eq, key, _, seen⟩ :=
      RemovalProof.clear s report k (distinct _ k order) (by omega)
    refine ⟨.Cleared ids, next, ?_, ?_, key, seen m⟩
    · have clear : report.state = .Clear := by
        cases h : report.state <;> simp [h, viewState] at selected ⊢
      simp [Records.apply, clear, run]
    · simp [V2.Program.applyReport, changes, project, selected, ← eq]
  | some v =>
    let r := updated report v now
    obtain ⟨stored, write, keys, marks, newTable⟩ :=
      insert s k m r (marked report v now) tick
    obtain ⟨inc, bound, _⟩ := V2.Program.putOrder
      ⟨record r, (table s).tick + 1⟩ _ order
    have ordered : V2.Program.Ordered (table stored).rows := by rw [newTable]; exact inc
    have size : stored.by_id.length ≤ Std.Usize.max := by
      have size' : (table stored).rows.length ≤ (table s).rows.length + 1 := by
        rw [newTable]; exact bound
      simp [table] at size'
      omega
    obtain ⟨victim, next, evict, eq, key, _, seen⟩ :=
      RemovalProof.eviction stored (!V2.Program.existing (table s) r.id) max
        keys (distinct _ keys ordered) size
    refine ⟨.Set r victim, next, ?_, ?_, key, seen marks⟩
    · have cloned := ProgramProof.clone r
      have build :
          (do
            let fresh ← StatusRecord.Insts.CoreCloneClone.clone r
            let saved ← Records.insert s fresh
            let (e, next) ← Records.evict saved (!V2.Program.existing (table s) r.id) max
            ok (Change.Set r e, next)) = ok (Change.Set r victim, next) := by
        simp only [cloned, bind_ok, write, evict]
        rfl
      unfold Records.apply
      have seen (v : ProgramState) : core.bool.Bool.then_some (V2.Program.ackable (state v)) false =
          ok (if V2.Program.ackable (state v) then some false else none) := by
        cases v <;> rfl
      cases h : report.state <;> simp only [h, viewState, Option.some.injEq, reduceCtorEq] at selected
        <;> subst v
      all_goals
        simp only [field, stringCopy, allowed, seen, existing _ k, bind_ok, decide_not, Bool.decide_eq_true]
        cases hk : report.kind <;> simp only [r, updated, hk, kind, core.option.Option.map,
          Records.apply.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrString.call_once, copied,
          Bind.bind, bind_ok, V2.Program.existing, table] at build ⊢ <;> exact build
    · rw [newTable] at eq
      simp only [changes, V2.Program.applyReport, project, selected, Option.map_some]
      change _ = V2.Program.publish (table s) max.val (record r)
      unfold V2.Program.publish
      erw [← eq]

private theorem collected (x : Option String) :
    ∃ ids, core.iter.traits.iterator.Iterator.collect.default
        (core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator String)
        (core.iter.traits.collect.FromIteratorVec String) x = ok ids ∧
      ids.val = x.toList := by
  have h : x.toList.length ≤ Std.Usize.max := by cases x <;> simp; scalar_tac
  refine ⟨alloc.vec.Vec.from _ h, ?_, by simp⟩
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
  cases x <;>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] <;>
    simp [core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
  rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
  simp [core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
  simp [show 1 ≤ Std.Usize.max from h]

theorem session (s : statuscheck.Session) (report : ProgramStatus)
    (now : String) (fits : now.toByteArray.size ≤ Std.U32.max)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length < Std.Usize.max) (tick : s.records.tick.val < Std.U64.max)
    (capacity : s.events.val.length + 2 ≤ Std.Usize.max) :
    let result := V2.Program.applyReport (table s.records) s.records_limit.val (project report) now
    ∃ next sent, Session.apply_status_report s report (toStr now fits) = ok next ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ table next.records = result.2 ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      V2.Program.Ordered (table next.records).rows ∧
      next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = result.1.map some := by
  obtain ⟨c, next, run, eq, key, seen⟩ :=
    update s.records report s.records_limit now fits k m order room tick
  have sorted := V2.Program.preservesOrder (table s.records) s.records_limit.val (project report) now order
  rw [← eq] at sorted
  dsimp only
  rw [← eq]
  cases c with
  | Cleared ids =>
    by_cases none : ids.val = []
    · refine ⟨{s with records := next}, [], ?_, rfl, rfl, rfl, key, seen, sorted, by simp, ?_⟩
      · simp [Session.apply_status_report, run, alloc.vec.Vec.is_empty, none]
      · simp [changes, V2.Program.removed, none]
    · let e := Event.ProgramStatusRemoved s.id ids StatusReason.Clear
      obtain ⟨out, add, app⟩ := push s.events e (by omega)
      refine ⟨{s with records := next, events := out}, [e], ?_, rfl, rfl, rfl, key, seen,
        sorted, app, ?_⟩
      · unfold e at add
        simp [Session.apply_status_report, run, alloc.vec.Vec.is_empty, none, add,
          alloc.string.String.Insts.CoreCloneClone.clone]
      · simp [changes, V2.Program.removed, none, e, status, reason]
  | Set r victim =>
    let e := Event.ProgramStatusChanged s.id r StatusReason.Report
    obtain ⟨more, add, app⟩ := push s.events e (by omega)
    obtain ⟨ids, collect, value⟩ := collected victim
    unfold e at add
    cases victim with
    | none =>
      refine ⟨{s with records := next, events := more}, [e], ?_, rfl, rfl, rfl, key, seen,
        sorted, app, ?_⟩
      · simp [Session.apply_status_report, run, alloc.vec.Vec.is_empty, add,
          alloc.string.String.Insts.CoreCloneClone.clone, collect, value,
          core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
      · simp [changes, V2.Program.removed, e, status, reason]
    | some id =>
      let removal := Event.ProgramStatusRemoved s.id ids StatusReason.Evicted
      obtain ⟨out, added, append⟩ := push more removal (by simp [app]; omega)
      refine ⟨{s with records := next, events := out}, [e, removal], ?_, rfl, rfl, rfl, key, seen,
        sorted, by simp [append, app], ?_⟩
      · unfold removal at added
        simp [Session.apply_status_report, run, alloc.vec.Vec.is_empty, add, added,
          alloc.string.String.Insts.CoreCloneClone.clone, collect, value,
          core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
      · simp [changes, V2.Program.removed, e, removal, status, reason, value]

theorem cleanup (s : statuscheck.Session) (why : StatusReason)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length ≤ Std.Usize.max) (capacity : s.events.val.length < Std.Usize.max) :
    let result := V2.Program.dropTransient (table s.records)
    ∃ next sent, Session.drop_transient_records s why = ok (!result.1.isEmpty, next) ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ table next.records = result.2 ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      V2.Program.Ordered (table next.records).rows ∧
      next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = (V2.Program.removed result.1 (reason why)).map some := by
  obtain ⟨ids, records, run, eq, key, _, seen⟩ :=
    RemovalProof.dropTransient s.records k (distinct _ k order) room
  have sorted : V2.Program.Ordered (table records).rows := by
    have equal : table records = (V2.Program.dropTransient (table s.records)).2 := congrArg Prod.snd eq
    rw [equal]
    exact List.Pairwise.filter _ order
  dsimp only
  rw [← eq]
  by_cases empty : ids.val = []
  · refine ⟨{s with records}, [], ?_, rfl, rfl, rfl, key, seen m, sorted, by simp, ?_⟩
    · simp [Session.drop_transient_records, run, alloc.vec.Vec.is_empty, empty]
    · simp [V2.Program.removed, empty]
  · let e := Event.ProgramStatusRemoved s.id ids why
    obtain ⟨out, add, append⟩ := push s.events e capacity
    refine ⟨{s with records, events := out}, [e], ?_, rfl, rfl, rfl, key, seen m, sorted,
      append, ?_⟩
    · unfold e at add
      simp [Session.drop_transient_records, run, alloc.vec.Vec.is_empty, empty, add,
        alloc.string.String.Insts.CoreCloneClone.clone]
    · simp [V2.Program.removed, empty, status, e]

theorem prompt (s : statuscheck.Session) (changed : Bool)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length ≤ Std.Usize.max) (capacity : s.events.val.length < Std.Usize.max) :
    let result := V2.Program.dropTransient (table s.records)
    ∃ next sent, Session.prompt_cleanup s changed = ok (changed || !result.1.isEmpty, next) ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ table next.records = result.2 ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      V2.Program.Ordered (table next.records).rows ∧ next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = (V2.Program.removed result.1 .prompt).map some := by
  obtain ⟨next, sent, run, id, limit, post, keys, marks, sorted, events, contents⟩ :=
    cleanup s .Prompt k m order room capacity
  exact ⟨next, sent, by simp [Session.prompt_cleanup, run],
    id, limit, post, keys, marks, sorted, events, contents⟩

theorem onExit (s : statuscheck.Session)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length ≤ Std.Usize.max) (capacity : s.events.val.length < Std.Usize.max) :
    let result := V2.Program.dropTransient (table s.records)
    ∃ next sent, Session.exit_cleanup s = ok next ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ table next.records = result.2 ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      V2.Program.Ordered (table next.records).rows ∧ next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = (V2.Program.removed result.1 .exit).map some := by
  obtain ⟨next, sent, run, id, limit, post, keys, marks, sorted, events, contents⟩ :=
    cleanup s .Exit k m order room capacity
  exact ⟨next, sent, by simp [Session.exit_cleanup, run],
    id, limit, post, keys, marks, sorted, events, contents⟩

end ReportProof

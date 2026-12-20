import Iterators
import Status.Funs
import V2.Program

open Aeneas Aeneas.Std Result statuscheck statuscheck.proto.message V2.Program

namespace ProgramProof

theorem stringCopy (s : String) (fits : s.toByteArray.size ≤ Std.U32.max) :
    core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
      (toStr s fits) = ok s := by
  simp only [core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, Result.ok.injEq,
    toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def]
  change String.fromUTF8Lossy ⟨(s.toByteArray.data.toList.map (fun b : UInt8 => UInt8.ofNat b.toNat)).toArray⟩ = s
  simp
  exact String.fromUTF8Lossy_eq_of_isValidUTF8 s.isValidUTF8

abbrev Cell := String × StatusRecord × Std.U64
abbrev Rows := List Cell

def state : ProgramState → V2.ProgramState
  | .Idle => .idle
  | .Working => .working
  | .Done => .done
  | .Blocked => .blocked
  | .Error => .error

def record (r : StatusRecord) : V2.StatusRecord :=
  ⟨r.id, state r.state, r.kind, r.app, r.title, r.msg,
    r.progress.map (·.val), r.updated_at, r.seen⟩

def reason : StatusReason → V2.StatusReason
  | .Report => .report
  | .Ack => .ack
  | .Restore => .restore
  | .Clear => .clear
  | .Evicted => .evicted
  | .Prompt => .prompt
  | .Exit => .exit

def status (id : String) : Event → Option V2.StatusChange
  | .ProgramStatusChanged session r why =>
    if id = session then some (.changed (record r) (reason why)) else none
  | .ProgramStatusRemoved session ids why =>
    if id = session then some (.removed ids.val (reason why)) else none
  | _ => none

theorem projection (r : StatusRecord) (why : StatusReason) (ids : alloc.vec.Vec String)
    (expected actual : String) :
    let st : ProgramState → V2.ProgramState
      | .Idle => .idle
      | .Working => .working
      | .Done => .done
      | .Blocked => .blocked
      | .Error => .error
    let cause : StatusReason → V2.StatusReason
      | .Report => .report
      | .Ack => .ack
      | .Restore => .restore
      | .Clear => .clear
      | .Evicted => .evicted
      | .Prompt => .prompt
      | .Exit => .exit
    let item : V2.StatusRecord := {
      id := r.id, state := st r.state, kind := r.kind, app := r.app, title := r.title
      msg := r.msg, progress := r.progress.map (·.val), updatedAt := r.updated_at, seen := r.seen }
    record r = item ∧
    status expected (.ProgramStatusChanged actual r why) =
      (if expected = actual then some (.changed item (cause why)) else none) ∧
    status expected (.ProgramStatusRemoved actual ids why) =
      (if expected = actual then some (.removed ids.val (cause why)) else none) :=
  ⟨rfl, rfl, rfl⟩

def row (c : Cell) : V2.Reported := ⟨record c.2.1, c.2.2.val⟩

def table (s : Records) : Table := ⟨s.tick.val, s.by_id.map row⟩

def Keyed (xs : Rows) : Prop := ∀ c ∈ xs, c.1 = c.2.1.id
def Marked (xs : Rows) : Prop := ∀ c ∈ xs, hasMark (record c.2.1)

theorem push {T : Type} (v : alloc.vec.Vec T) (x : T)
    (room : v.val.length < Std.Usize.max) :
    ∃ next, v.push x = ok next ∧ next.val = v.val ++ [x] := by
  have h := v.push_spec x room
  cases e : v.push x <;> simp_all

private theorem copyOption {T : Type} (c : core.clone.Clone T)
    (same : ∀ x, c.clone x = ok x) (x : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone c x = ok x := by
  cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, same]

theorem clone (r : StatusRecord) :
    StatusRecord.Insts.CoreCloneClone.clone r = ok r := by
  unfold StatusRecord.Insts.CoreCloneClone.clone
  simp only [alloc.string.String.Insts.CoreCloneClone.clone,
    ProgramState.Insts.CoreCloneClone.clone,
    copyOption alloc.string.String.Insts.CoreCloneClone (fun _ => rfl),
    copyOption core.clone.CloneU8 (fun _ => rfl),
    copyOption core.clone.CloneBool (fun _ => rfl), bind_ok]

private theorem contains (ids : Slice String) (id : String) :
    core.slice.Slice.contains alloc.string.String.Insts.CoreCmpPartialEqString ids id =
      ok (ids.val.contains id) := by
  unfold core.slice.Slice.contains
  induction ids.val with
  | nil => rfl
  | cons x xs ih =>
    rw [List.anyM_cons, List.contains_cons]
    by_cases h : id = x
    · subst x; simp [alloc.string.String.Insts.CoreCmpPartialEqString.eq, pure]
    · have ne : (id == x) = false := by simpa using h
      simpa [alloc.string.String.Insts.CoreCmpPartialEqString.eq, ne] using ih

private theorem included (ids : Option (Slice String)) (id : String) :
    core.option.Option.is_none_or
      Records.ack.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceStringBool ids id =
        ok ((ids.map (·.val)).all (·.contains id)) := by
  cases ids with
  | none => rfl
  | some xs => exact contains xs id

private theorem unseen (r : StatusRecord) (h : hasMark (record r)) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool r.seen (some false) =
    ok (ackable (record r).state && (record r).seen == some false) := by
  unfold hasMark at h
  rw [← h]
  change _ = ok (r.seen.isSome && r.seen == some false)
  cases r.seen with
  | none => rfl
  | some b => cases b <;> rfl

private def marked (r : StatusRecord) := {r with seen := some true}

private theorem body (r : StatusRecord) (tick : Std.U64) (xs : Rows) (h : hasMark (record r))
    (back : Rows → Rows) (ids : Option (Slice String)) (out : alloc.vec.Vec StatusRecord) :
    Records.ack_loop.body ids ((r.id, r, tick) :: xs) back out =
      if V2.Program.target (ids.map (·.val)) (record r) then do
        let more ← out.push (marked r)
        ok (ControlFlow.cont (xs, fun rest => back ((r.id, marked r, tick) :: rest), more))
      else ok (ControlFlow.cont (xs, fun rest => back ((r.id, r, tick) :: rest), out)) := by
  unfold Records.ack_loop.body
  rw [alloc.collections.btree.map.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next,
    bind_ok]
  change Aeneas.Std.bind
    (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool r.seen (some false)) _ = _
  simp only [unseen r h, included, clone, bind_ok]
  unfold V2.Program.target
  cases hit : (ackable (record r).state && (record r).seen == some false)
  · rfl
  · change _ = if (true && (ids.map (·.val)).all (·.contains r.id)) then _ else _
    cases pick : (ids.map (·.val)).all (·.contains r.id) <;> rfl

private theorem ackLoop (xs : Rows) (keys : Keyed xs) (marks : Marked xs)
    (back : Rows → Rows) (ids : Option (Slice String)) (out : alloc.vec.Vec StatusRecord)
    (room : out.val.length + xs.length ≤ Std.Usize.max) :
    let requested := ids.map (·.val)
    ∃ next rows, Records.ack_loop xs back ids out = ok (next, back rows) ∧
      next.val.map record = out.val.map record ++ acked requested (xs.map row) ∧
      Keyed rows ∧ Marked rows ∧ rows.map row = (xs.map row).map (update requested) := by
  induction xs generalizing back out with
  | nil =>
    exact ⟨out, [], by unfold Records.ack_loop; rw [loop.eq_1]
                       simp [Records.ack_loop.body,
                         alloc.collections.btree.map.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next],
      by simp [acked], keys, marks, rfl⟩
  | cons x xs ih =>
    obtain ⟨id, r, tick⟩ := x
    simp only [Keyed, Marked, List.forall_mem_cons] at keys marks
    obtain ⟨rfl, keys⟩ := keys
    obtain ⟨has, marks⟩ := marks
    specialize ih keys marks
    simp only [List.length_cons] at room
    dsimp only
    unfold Records.ack_loop
    rw [loop.eq_1]
    simp only [body r tick xs has]
    cases selected : V2.Program.target (ids.map (·.val)) (record r)
    · obtain ⟨next, rows, run, eq, k, valid, post⟩ := ih (fun rest => back ((r.id, r, tick) :: rest))
        out (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine ⟨next, (r.id, r, tick) :: rows, run, ?_, ?_, ?_, ?_⟩
      · simpa only [acked, List.map_cons, List.filter_cons, row, selected, Bool.false_eq_true,
          ↓reduceIte] using eq
      · exact List.forall_mem_cons.mpr ⟨rfl, k⟩
      · exact List.forall_mem_cons.mpr ⟨has, valid⟩
      · simp only [List.map_cons, post, update, row, selected,
          Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨more, add, added⟩ := push out (marked r) (by omega)
      obtain ⟨next, rows, run, eq, k, valid, post⟩ := ih (fun rest => back ((r.id, marked r, tick) :: rest))
        more (by simp [added]; omega)
      simp only [↓reduceIte, add, bind_ok]
      refine ⟨next, (r.id, marked r, tick) :: rows, run, ?_, ?_, ?_, ?_⟩
      · rw [eq, added]
        simp only [acked, List.map_cons, List.filter_cons, row, selected, ↓reduceIte,
          List.map_append, List.map_nil, List.append_assoc, List.singleton_append]
        rfl
      · exact List.forall_mem_cons.mpr ⟨rfl, k⟩
      · refine List.forall_mem_cons.mpr ⟨?_, valid⟩
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp selected).1).1.symm
      · simp only [List.map_cons, post, update, row,
          selected, ↓reduceIte]
        rfl

theorem acknowledge (s : Records) (keys : Keyed s.by_id) (marks : Marked s.by_id)
    (ids : Option (Slice String)) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ out next, Records.ack s ids = ok (out, next) ∧
      out.val.map record = acked (ids.map (·.val)) (table s).rows ∧
      Keyed next.by_id ∧ Marked next.by_id ∧ next.tick = s.tick ∧
      (table next).rows = (ack (ids.map (·.val)) (table s).rows).2 := by
  obtain ⟨out, rows, run, eq, k, valid, post⟩ :=
    ackLoop s.by_id keys marks (fun im => im) ids (alloc.vec.Vec.new _) (by simpa)
  refine ⟨out, {s with by_id := rows}, ?_, ?_, k, valid, rfl, post⟩
  · simp [Records.ack, MutABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKMutAVIterMut.into_iter,
      run]
  · simpa [table] using eq

private theorem tree (xs : Rows) (keys : Keyed xs) (marks : Marked xs)
    (r : StatusRecord) (h : hasMark (record r)) (i : Std.U64) :
    ∃ old ys, alloc.collections.btree.map.BTreeMap.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone alloc.string.String.Insts.CoreCmpOrd
        xs r.id (r, i) = ok (old, ys) ∧
      Keyed ys ∧ Marked ys ∧ ys.map row = put ⟨record r, i.val⟩ (xs.map row) := by
  induction xs with
  | nil =>
    refine ⟨none, [(r.id, r, i)], ?_, ?_, ?_, rfl⟩
    · simp [alloc.collections.btree.map.BTreeMap.insert]
    · simp [Keyed]
    · simp [Marked, h]
  | cons x xs ih =>
    obtain ⟨id, a, t⟩ := x
    simp only [Keyed, Marked, List.forall_mem_cons] at keys marks
    obtain ⟨rfl, keys⟩ := keys
    obtain ⟨ha, marks⟩ := marks
    obtain ⟨old, ys, run, k, valid, post⟩ := ih keys marks
    rw [alloc.collections.btree.map.BTreeMap.insert]
    simp only [alloc.string.String.Insts.CoreCmpOrd, alloc.string.String.Insts.CoreCmpOrd.cmp,
      bind_ok, List.map_cons, put]
    change ∃ x z, _ ∧ Keyed z ∧ Marked z ∧ z.map row =
      match compare r.id a.id with
      | .lt => ⟨record r, i.val⟩ :: row (a.id, a, t) :: xs.map row
      | .eq => ⟨record r, i.val⟩ :: xs.map row
      | .gt => row (a.id, a, t) :: put ⟨record r, i.val⟩ (xs.map row)
    cases order : compare r.id a.id with
    | lt =>
      refine ⟨none, (r.id, r, i) :: (a.id, a, t) :: xs, rfl, ?_, ?_, rfl⟩
      · exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨rfl, keys⟩⟩
      · exact List.forall_mem_cons.mpr ⟨h, List.forall_mem_cons.mpr ⟨ha, marks⟩⟩
    | eq =>
      refine ⟨some (a, t), (a.id, r, i) :: xs, rfl, ?_, ?_, rfl⟩
      · exact List.forall_mem_cons.mpr ⟨(_root_.Std.LawfulEqOrd.eq_of_compare order).symm, keys⟩
      · exact List.forall_mem_cons.mpr ⟨h, marks⟩
    | gt =>
      refine ⟨old, (a.id, a, t) :: ys, ?_, ?_, ?_, ?_⟩
      · simp only [alloc.string.String.Insts.CoreCmpOrd] at run
        simp only [run, bind_ok]
        rfl
      · exact List.forall_mem_cons.mpr ⟨rfl, k⟩
      · exact List.forall_mem_cons.mpr ⟨ha, valid⟩
      · simp [post]

theorem insert (s : Records) (keys : Keyed s.by_id) (marks : Marked s.by_id)
    (r : StatusRecord) (h : hasMark (record r)) (room : s.tick.val < Std.U64.max) :
    ∃ next, Records.insert s r = ok next ∧ Keyed next.by_id ∧ Marked next.by_id ∧
      table next = store (table s) (record r) := by
  unfold Records.insert
  have succeeds : ∃ i, (s.tick + 1#u64) = ok i ∧ i.val = s.tick.val + 1 := by
    have add := UScalar.add_spec (x := s.tick) (y := 1#u64) (by scalar_tac)
    cases e : (s.tick + 1#u64) <;> simp_all
  obtain ⟨i, add, eq⟩ := succeeds
  rw [add, bind_ok]
  obtain ⟨old, ys, run, k, valid, post⟩ := tree s.by_id keys marks r h i
  refine ⟨⟨ys, i⟩, ?_, k, valid, ?_⟩
  · simp only [alloc.string.String.Insts.CoreCloneClone.clone, bind_ok, run]
    rfl
  · simp [table, store, post, eq]

def drops (input : List StatusRecord) :=
  ((input.map record).filter (fun r => V2.Program.transient r.state)).map (·.id)

def restoreTo (start : Table) (input : List StatusRecord) :=
  ((input.map record).filter (fun r => !V2.Program.transient r.state)).foldl store start

theorem discarded (r : StatusRecord) :
    statuscheck.transient r = ok (V2.Program.transient (record r).state) := by
  cases h : r.state <;> simp [record, statuscheck.transient, state, V2.Program.transient, h]

theorem nextInput {T : Type} (r : T) (rest : List T)
    (size : (r :: rest).length ≤ Std.Usize.max) (tail : rest.length ≤ Std.Usize.max) :
    alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.from (r :: rest) size) =
      ok (some r, (alloc.vec.Vec.from rest tail : alloc.vec.into_iter.IntoIter T)) := by
  exact IteratorProof.nextSome (IteratorProof.iterOf (r :: rest) size) (x := r) (by simp [IteratorProof.iterOf]) tail

private theorem loadLoop (items : List StatusRecord) (s : Records) (out : alloc.vec.Vec String)
    (keys : Keyed s.by_id) (marks : Marked s.by_id)
    (wf : ∀ r ∈ items, hasMark (record r))
    (room : out.val.length + items.length ≤ Std.Usize.max)
    (bound : s.tick.val + items.length ≤ Std.U64.max)
    (size : items.length ≤ Std.Usize.max) :
    ∃ next removed, Records.load_loop (alloc.vec.Vec.from items size) s out = ok (next, removed) ∧
      removed.val = out.val ++ drops items ∧ Keyed next.by_id ∧ Marked next.by_id ∧
      table next = restoreTo (table s) items := by
  induction items generalizing s out with
  | nil =>
    refine ⟨s, out, ?_, by simp [drops], keys, marks, rfl⟩
    unfold Records.load_loop
    rw [loop.eq_1]
    have endOfInput : alloc.vec.into_iter.IteratorIntoIter.next
        (alloc.vec.Vec.from ([] : List StatusRecord) size) = ok (none, (alloc.vec.Vec.from [] size : alloc.vec.into_iter.IntoIter StatusRecord)) := rfl
    have nil : Records.load_loop.body (alloc.vec.Vec.from [] size) s out = ok (.done (s, out)) := by
      unfold Records.load_loop.body
      erw [endOfInput, bind_ok]
      rfl
    simp only [nil, bind_ok]
  | cons r rest ih =>
    simp only [List.length_cons] at size room bound
    simp only [List.forall_mem_cons] at wf
    have tail : rest.length ≤ Std.Usize.max := by omega
    unfold Records.load_loop
    rw [loop.eq_1]
    have cons : Records.load_loop.body (alloc.vec.Vec.from (r :: rest) size) s out =
        (if V2.Program.transient (record r).state then do
          let more ← out.push r.id
          ok (ControlFlow.cont ((alloc.vec.Vec.from rest tail : alloc.vec.into_iter.IntoIter StatusRecord), s, more))
        else do
          let saved ← s.insert r
          ok (ControlFlow.cont ((alloc.vec.Vec.from rest tail : alloc.vec.into_iter.IntoIter StatusRecord), saved, out))) := by
      unfold Records.load_loop.body
      erw [nextInput _ _ _ tail, bind_ok]
      change Aeneas.Std.bind (statuscheck.transient r) _ = _
      rw [discarded, bind_ok]
    simp only [cons]
    cases gone : V2.Program.transient (record r).state
    · obtain ⟨saved, run, k, m, post⟩ := insert s keys marks r wf.1 (by omega)
      have tick : saved.tick.val = s.tick.val + 1 := congrArg Table.tick post
      obtain ⟨next, removed, done, eq, valid, seen, after⟩ :=
        ih saved out k m wf.2 (by omega) (by omega) tail
      refine ⟨next, removed, ?_, ?_, valid, seen, ?_⟩
      · simp only [run, bind_ok, Bool.false_eq_true, ↓reduceIte]
        exact done
      · simpa [drops, gone] using eq
      · simpa [restoreTo, gone, post] using after
    · obtain ⟨more, run, added⟩ := push out r.id (by omega)
      obtain ⟨next, removed, done, eq, valid, seen, after⟩ :=
        ih s more keys marks wf.2 (by simp [added]; omega) (by omega) tail
      refine ⟨next, removed, ?_, ?_, valid, seen, ?_⟩
      · simp only [run, bind_ok, ↓reduceIte]
        exact done
      · simpa [added, drops, gone, show (record r).id = r.id from rfl] using eq
      · simpa [restoreTo, gone] using after

theorem load (input : alloc.vec.Vec StatusRecord)
    (wf : ∀ r ∈ input.val, hasMark (record r))
    (bound : input.val.length ≤ Std.U64.max) :
    ∃ out, Records.load input = ok out ∧ Keyed out.records.by_id ∧ Marked out.records.by_id ∧
      out.dropped.val = drops input.val ∧ table out.records = restored (input.val.map record) := by
  let empty : Records := ⟨[], 0#u64⟩
  obtain ⟨s, ids, run, gone, keys, marks, post⟩ :=
    loadLoop input.val empty (alloc.vec.Vec.new _) (by simp [Keyed, empty])
      (by simp [Marked, empty]) wf (by simp) (by simpa [empty] using bound)
      input.property
  refine ⟨⟨s, ids⟩, ?_, keys, marks, ?_, ?_⟩
  · have init : Records.Insts.CoreDefaultDefault.default = ok empty := by
      simp [Records.Insts.CoreDefaultDefault.default, empty,
        alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
        core.default.DefaultU64.default]
      apply UScalar.eq_of_val_eq
      rfl
    have loop : Records.load_loop input empty (alloc.vec.Vec.new _) = ok (s, ids) := by
      rw [alloc.vec.Vec.val_from] at run
      exact run
    unfold Records.load
    erw [init, bind_ok, alloc.vec.IntoIteratorVec.into_iter, bind_ok, loop, bind_ok]
    rfl
  · simpa using gone
  · rw [post]
    rfl

theorem restoredAck (input : alloc.vec.Vec StatusRecord)
    (wf : ∀ r ∈ input.val, hasMark (record r)) (bound : input.val.length ≤ Std.U64.max)
    (ids : Option (Slice String)) (limit : Nat) (space : limit ≤ Std.Usize.max)
    (fit : ((input.val.map record).filter (!V2.Program.transient ·.state)).length ≤ limit) :
    let rows := (restored (input.val.map record)).rows
    let requested := ids.map (·.val)
    ∃ loaded first once second twice,
      Records.load input = ok loaded ∧
      validLoad limit (input.val.map record) (table loaded.records) ∧
      Records.ack loaded.records ids = ok (first, once) ∧
      first.val.map record = acked requested rows ∧
      (table once).rows = (ack requested rows).2 ∧
      Records.ack once ids = ok (second, twice) ∧
      second.val = [] ∧ table twice = table once ∧
      Records.impl.tick twice = ok loaded.records.tick := by
  obtain ⟨loaded, ran, k, m, _, result⟩ := load input wf bound
  have fits : validLoad limit (input.val.map record) (table loaded.records) := by
    rw [result]
    exact restoredLimit limit _ fit
  have room : loaded.records.by_id.length ≤ Std.Usize.max := by
    simpa [table] using fits.2.trans space
  obtain ⟨first, once, run, replies, keys, marks, tick, rows⟩ :=
    acknowledge loaded.records k m ids room
  have next : once.by_id.length ≤ Std.Usize.max := by
    have h := congrArg List.length rows
    simp [table, ack] at h
    exact h.le.trans room
  obtain ⟨second, twice, run', replies', _, _, tick', rows'⟩ :=
    acknowledge once keys marks ids next
  have again := ackOnce (ids.map (·.val)) (table loaded.records).rows
  rw [rows, again] at rows'
  have fixed : (table twice).rows = (table once).rows := rows'.trans rows.symm
  have empty : second.val = [] := by
    have no := congrArg Prod.fst again
    simp only [ack, List.map_eq_nil_iff] at no
    rw [rows] at replies'
    exact List.map_eq_nil_iff.mp (replies'.trans no)
  rw [result] at replies rows
  refine ⟨loaded, first, once, second, twice, ran, fits, run, replies, rows, run', empty, ?_, ?_⟩
  · simp only [table] at fixed ⊢
    rw [tick', fixed]
  · rw [Records.impl.tick, tick', tick]

end ProgramProof

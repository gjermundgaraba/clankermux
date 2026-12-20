import V2.Signals
import Signals.Funs

open Aeneas Aeneas.Std Result signals V2.Signals
open alloc.vec
set_option maxHeartbeats 1400000

namespace SignalProof

theorem compareBytes (s t : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq s t = ok (signals.os.bytes s == signals.os.bytes t) := by
  have same : (fun u : Std.U8 => UScalar.mk (ty := .U8) (UInt8.ofNat u.val).toBitVec) = id := by
    funext u
    apply UScalar.eq_of_val_eq
    change (UInt8.ofNat u.val).toNat = u.val
    exact UInt8.toNat_ofNat_of_lt (by change _ < 256; scalar_tac)
  have back : ∀ x : Str, (signals.os.bytes x).map (fun b => UScalar.mk (ty := .U8) b.toBitVec) = Slice.val x := by
    intro x
    simp only [signals.os.bytes, List.map_map, Function.comp_def, same, List.map_id]
  by_cases h : s = t
  · simp [Str.Insts.CoreCmpPartialEqStr.eq, h]
  · have ne : signals.os.bytes s ≠ signals.os.bytes t := by
      intro hb
      apply h
      apply Slice.ext
      rw [← back s, ← back t, hb]
    simp [Str.Insts.CoreCmpPartialEqStr.eq, ne, h]

theorem nextNil {T : Type} (b : ([] : List T).length ≤ Std.Usize.max) :
    into_iter.IteratorIntoIter.next (Vec.from [] b) = ok (none, Vec.from [] b) := by
  unfold into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i h; simp at h

theorem nextCons {T : Type} (x : T) (xs : List T)
    (b : (x :: xs).length ≤ Std.Usize.max) :
    into_iter.IteratorIntoIter.next (Vec.from (x :: xs) b) =
      ok (some x, Vec.from xs (by simp at b; omega)) := by
  unfold into_iter.IteratorIntoIter.next
  split <;> rename_i h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private theorem filterM {T U F : Type} (f : F → T → Result (Option U × F)) (a : F)
    (p : T → Option U) (h : ∀ x, f a x = ok (p x, a)) (xs : List T) :
    signals.os.filterMap f xs a = ok (xs.filterMap p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [signals.os.filterMap, h, e, ih]

private theorem filtered {T F : Type} (f : core.ops.function.FnMut F T Bool) (a : F)
    (p : T → Bool) (h : ∀ x, f.call_mut a x = ok (p x, a)) (xs : List T) :
    signals.os.filtered f xs a = signals.os.vector (xs.filter p) := by
  unfold signals.os.filtered
  rw [filterM _ _ (fun x => if p x then some x else none) (by intro x; simp [h]), bind_ok]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e, ih]

def entries (proc : signals.os.Proc) := (proc (toStr "/proc")).getD []

def parsed (e : signals.os.Entry) := e.fileName.bind signals.os.integer

private theorem parse (e : signals.os.Entry) :
    linux_pids.closure.Insts.CoreOpsFunctionFnMutTupleEntryOptionI32.call_mut () e =
      ok (parsed e, ()) := by
  cases hname : e.fileName with
  | none =>
    simp [linux_pids.closure.Insts.CoreOpsFunctionFnMutTupleEntryOptionI32.call_mut,
      signals.os.Entry.file_name, signals.os.Path.to_str, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, parsed, hname]
  | some s =>
    cases h : signals.os.integer s <;>
      simp [linux_pids.closure.Insts.CoreOpsFunctionFnMutTupleEntryOptionI32.call_mut,
        signals.os.Entry.file_name, signals.os.Path.to_str, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        signals.os.parse, core.result.Result.ok, h, parsed, hname]

def directoryRow (e : Option signals.os.Entry) :=
  e.map (fun s0 => s0.fileName.map fun s => (signals.os.integer s).map (·.val))

private theorem readNames (xs : signals.os.Entries) :
    (((xs.filterMap id).filterMap parsed).map (·.val)) = fromProc (xs.map directoryRow) := by
  unfold fromProc
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at ih
    rcases x with _ | ⟨_ | s, _⟩
    · simp [directoryRow, ih]; rfl
    · simp [directoryRow, parsed, List.filterMap_cons, ih]; rfl
    · cases h : signals.os.integer s <;> simp [directoryRow, parsed, ih, h] <;> rfl

theorem linuxPids (proc : signals.os.Proc) (bound : (entries proc).length ≤ Std.Usize.max) :
    ∃ result, linux_pids proc = ok result ∧
      result.val.map (·.val) = fromProc ((entries proc).map directoryRow) := by
  have size : (((entries proc).filterMap id).filterMap parsed).length ≤ Std.Usize.max :=
    (List.length_filterMap_le ..).trans ((List.length_filterMap_le ..).trans bound)
  refine ⟨.from _ size, ?_, by rw [Vec.from_val]; exact readNames _⟩
  simp only [linux_pids, signals.os.directory, signals.os.Entries.flatten, signals.os.Rows.filter_map, bind_ok,
    filterM _ () parsed parse, signals.os.Numbers.collect]
  unfold signals.os.vector
  split <;> first | rfl | exact False.elim (by rename_i h; exact h size)

def link (path : Str) (fd : signals.os.Entry) :=
  fd.target.any (fun x => signals.os.bytes x == signals.os.bytes path)

private theorem links (xs : signals.os.Files) (path : Str) :
    signals.os.Files.any linux_holders.closure.Insts.CoreOpsFunctionFnMutTupleEntryBool xs path =
      ok (List.any xs (link path)) := by
  have test (fd : signals.os.Entry) :
      linux_holders.closure.Insts.CoreOpsFunctionFnMutTupleEntryBool.call_mut path fd =
        ok (link path fd, path) := by
    cases htarget : fd.target <;>
      simp [linux_holders.closure.Insts.CoreOpsFunctionFnMutTupleEntryBool.call_mut,
        signals.os.Entry.path, signals.os.read_link, core.result.Result.is_ok_and,
        linux_holders.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePathBool.call_once,
        signals.os.Path.as_os_str, compareBytes, link, htarget]
  unfold signals.os.Files.any
  induction xs with
  | nil => simp [signals.os.search]
  | cons fd xs ih =>
    cases h : link path fd <;> simp [signals.os.search, test, h, ih]

def files (v : signals.os.View) (p : Std.I32) :=
  (v.files p).map (·.map (·.map (fun fd => fd.target.map signals.os.bytes)))

theorem linked (v : signals.os.View) (p : Std.I32) (path : Str) :
    linuxHolder (signals.os.bytes path) (files v p) =
      ((v.files p).getD [] |>.filterMap id).any (link path) := by
  unfold linuxHolder files
  cases v.files p with
  | none => rfl
  | some xs =>
    induction xs with
    | nil => rfl
    | cons fd xs ih =>
      simp [link] at ih
      rcases fd with _ | ⟨_, _ | s⟩ <;> simp [link, ih]

abbrev Iterator := into_iter.IntoIter Std.I32
abbrev Output := Vec Std.U32
abbrev Step := Iterator → Output → Result (ControlFlow (Iterator × Output) Output)

def cast (p : Std.I32) : Std.U32 := ⟨p.bv⟩

private theorem gather (f : Step) (pick : Std.I32 → Bool)
    (empty : ∀ out, f (Vec.from [] (by simp)) out = ok (.done out))
    (step : ∀ x xs b out, (out : Output).val.length < Std.Usize.max →
      ∃ next, f (Vec.from (x :: xs) b) out =
        ok (.cont (Vec.from xs (by simp at b; omega), next)) ∧
        next.val = out.val ++ if pick x then [cast x] else [])
    (xs : List Std.I32) (b : xs.length ≤ Std.Usize.max)
    (out : Output) (room : out.val.length + xs.length ≤ Std.Usize.max) :
    ∃ result,
      loop (fun (it, acc) => f it acc) (Vec.from xs b, out) = ok result ∧
      result.val = out.val ++ selectHolders cast pick xs := by
  induction xs generalizing out with
  | nil =>
    rw [loop.eq_1]
    exact ⟨out, by simp [empty, Iterator, into_iter.IntoIter], by simp [selectHolders]⟩
  | cons x xs ih =>
    rw [loop.eq_1]
    simp at room
    have small : xs.length ≤ Std.Usize.max := by omega
    obtain ⟨next, run, post⟩ := step x xs b out (by omega)
    have enough : next.val.length + xs.length ≤ Std.Usize.max := by
      rw [post]; split <;> simp <;> omega
    obtain ⟨result, rest, eq⟩ := ih small next enough
    refine ⟨result, by simp [run, Iterator, into_iter.IntoIter]; exact rest, ?_⟩
    cases h : pick x <;> simp [eq, post, selectHolders, h]

private theorem push (out : Output) (pid : Std.I32) (room : out.val.length < Std.Usize.max) :
    ∃ next, out.push (cast pid) = ok next ∧ next.val = out.val ++ [cast pid] := by
  have fits : out.val.length + 1 ≤ Std.Usize.max := room
  simp [Vec.push, fits, List.concat_eq_append]

theorem linuxHolders (v : signals.os.View) (xs : Vec Std.I32) (path : Str) :
    ∃ result, linux_holders v xs path = ok result ∧
      result.val = selectHolders cast (fun p => linuxHolder (signals.os.bytes path) (files v p)) xs.val := by
  let f := linux_holders_loop.body v path
  let pick := fun p => linuxHolder (signals.os.bytes path) (files v p)
  have run := gather f pick (by
    intro out; simp [f, linux_holders_loop.body, nextNil, Iterator, into_iter.IntoIter])
    (by
      intro x rest b out room
      obtain ⟨next, hp, hv⟩ := push out x room
      unfold cast at hp
      simp only [pick, linked]
      cases hf : v.files x with
      | none =>
        exact ⟨out, by simp [f, linux_holders_loop.body, nextCons, Iterator, into_iter.IntoIter, signals.os.fds, hf], by simp⟩
      | some rows =>
        cases he : (rows.filterMap (fun x => x)).any (link path)
        · exact ⟨out, by simp [-List.any_eq_true, -List.any_filterMap, f, linux_holders_loop.body, nextCons, Iterator, into_iter.IntoIter,
            signals.os.fds, hf, signals.os.Fds.flatten, links, he], by simp only [Option.getD, id_eq, he]; simp⟩
        · exact ⟨next, by simp [-List.any_eq_true, -List.any_filterMap, f, linux_holders_loop.body, nextCons, Iterator, into_iter.IntoIter,
            signals.os.fds, hf, signals.os.Fds.flatten, links, he, core.num.I32.cast_unsigned, hp], by simpa only [Option.getD, id_eq, he, ite_true] using hv⟩)
    xs.val xs.property (Vec.new Std.U32) (by simp [Vec.new])
  rw [Vec.val_from] at run
  simpa [linux_holders, linux_holders_loop, IntoIteratorVec.into_iter,
    Iterator, into_iter.IntoIter, Vec.new, f, pick] using run

private theorem capacityGood (n : Std.I32) (h : 0 < n.val) :
    ∃ x : Std.Usize, Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from n =
      ok (.Ok x) ∧ x.val = n.val.toNat ∧ 1#usize ≤ x := by
  unfold Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  split
  · omega
  · exact ⟨_, rfl, by scalar_tac, by scalar_tac⟩

private theorem byteCount (n : Std.I32) :
    ∃ r x, Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from n = ok r ∧
      core.result.Result.unwrap_or r 0#usize = x ∧ x.val = n.val.toNat := by
  unfold Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from
  split
  · exact ⟨_, _, rfl, rfl, by simp [core.result.Result.unwrap_or]; omega⟩
  · exact ⟨_, _, rfl, rfl, by simp [core.result.Result.unwrap_or]⟩

theorem darwinPids (n got : Std.I32) (pids : Vec Std.I32) :
    ∃ result, darwin_pids n pids got = ok result ∧
      result.val.map (·.val) = listed n.val got.val (pids.val.map (·.val)) := by
  by_cases pos : 0 < n.val
  · obtain ⟨cap, capOk, capVal, valid⟩ := capacityGood n pos
    obtain ⟨r, bytes, readOk, d, gotVal⟩ := byteCount got
    obtain ⟨x, hx, vx⟩ := UScalar.div_spec cap (y := 4#usize) (by decide)
    obtain ⟨y, hy, vy⟩ := UScalar.div_spec bytes (y := 4#usize) (by decide)
    have h : ∀ p, darwin_pids.closure.Insts.CoreOpsFunctionFnMutTupleShared0I32Bool.call_mut () p =
        ok (decide (p.val > 0), ()) := by
      intro p
      simp [darwin_pids.closure.Insts.CoreOpsFunctionFnMutTupleShared0I32Bool.call_mut]
    let entries := (pids.val.take x.val).take y.val
    let selected := entries.filter (·.val > 0)
    have b : selected.length ≤ Std.Usize.max := by
      apply (List.length_filter_le ..).trans
      unfold entries; simp
    refine ⟨.from _ b, ?_, ?_⟩
    · simp only [darwin_pids, capOk, bind_ok, valid, ite_true, signals.os.pid_size, hx, signals.os.fill, readOk,
        lift, d, hy, alloc.vec.Vec.truncate, Vec.from_val, signals.alloc.vec.Vec.retain,
        filtered darwin_pids.closure.Insts.CoreOpsFunctionFnMutTupleShared0I32Bool () (fun p => decide (p.val > 0)) h]
      unfold signals.os.vector
      split <;> rfl
    · rw [Vec.from_val]
      simp [selected, entries, vx, vy, capVal, gotVal, listed, limitRows,
        List.take_take, Nat.min_comm, ← List.map_take, List.filter_map, Function.comp_def]
  · have hn : n.val.toNat = 0 := by omega
    rcases lt_or_eq_of_le (le_of_not_gt pos) with h | h
    · simp [darwin_pids, Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from,
        h, listed, limitRows, hn, Vec.new]
    · simp [darwin_pids, Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from,
        h, listed, limitRows, Vec.new]

def hit (v : signals.os.View) (path : Str) (len pid : Std.I32) (fd : Fd) :=
  let (got, info) := v.inspect pid fd.proc_fd len
  decide (got = len) && signals.os.bytes info == signals.os.bytes path

theorem darwinFiles (v : signals.os.View) (path : Str) (len pid : Std.I32) (out : Output)
    (room : out.val.length < Std.Usize.max) (rows : List Fd) (b : rows.length ≤ Std.Usize.max) :
    ∃ next, darwin_holders_loop0_loop0 (Vec.from rows b) v path len out pid = ok next ∧
      next.val = out.val ++ if rows.any (hit v path len pid) then [cast pid] else [] := by
  induction rows with
  | nil =>
    unfold darwin_holders_loop0_loop0
    erw [loop.eq_1]
    exact ⟨out, by simp [darwin_holders_loop0_loop0.body, into_iter.IntoIter, nextNil], by simp⟩
  | cons fd rows ih =>
    obtain ⟨tail, run, post⟩ := ih (by simp at b; omega)
    have step : darwin_holders_loop0_loop0 (Vec.from (fd :: rows) b) v path len out pid =
        if hit v path len pid fd then out.push (cast pid)
        else darwin_holders_loop0_loop0 (Vec.from rows (by simp at b; omega)) v path len out pid := by
      unfold darwin_holders_loop0_loop0
      erw [loop.eq_1]
      cases e : v.inspect pid fd.proc_fd len with
      | mk got info =>
        obtain ⟨next, hp, _⟩ := push out pid room
        unfold cast at hp
        by_cases eq : got.val = len.val <;> by_cases c : signals.os.bytes info = signals.os.bytes path <;>
          simp [darwin_holders_loop0_loop0.body, into_iter.IntoIter, nextCons,
            signals.os.inspect, e, eq, c, signals.os.Path.as_os_str, compareBytes,
            hit, hp, cast, core.num.I32.cast_unsigned]
    rw [step]
    cases hx : hit v path len pid fd with
    | false => exact ⟨tail, run, by simpa [hx] using post⟩
    | true => simpa [hx] using push out pid room

def fdRow (r : Std.I32 × Std.U32) : Fd := ⟨r.1, r.2⟩

def vnodeFiles (v : signals.os.View) (path : Str) (vnode : Std.U32) (len pid : Std.I32) :=
  let (rows, got) := v.rows pid
  darwinHolder (signals.os.bytes path) vnode.val len.val (v.capacity pid).val got.val
    (rows.map fun (r : Std.I32 × Std.U32) => (r.1, r.2.val))
    (fun fd =>
      let (size, file) := v.inspect pid fd len
      (size.val, signals.os.bytes file))

def kind (vnode : Std.U32) (fd : Fd) := decide (fd.proc_fdtype = vnode)

private theorem fdSelection (v : signals.os.View) (path : Str) (vnode : Std.U32) (len pid : Std.I32) :
    vnodeFiles v path vnode len pid =
      ((((limitRows 8 (v.capacity pid).val (v.rows pid).2.val (v.rows pid).1).map fdRow).filter
        (kind vnode)).any (hit v path len pid)) := by
  unfold vnodeFiles darwinHolder limitRows
  simp only [← List.map_take]
  generalize List.take _ _ = rows
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨fd,ty⟩
    have hk : ty = vnode ↔ ty.val = vnode.val := ⟨congrArg UScalar.val, UScalar.val_eq_imp _ _⟩
    cases e : v.inspect pid fd len with
    | mk got info =>
      have hl : got = len ↔ got.val = len.val := ⟨congrArg IScalar.val, IScalar.val_eq_imp _ _⟩
      simp only [List.map_cons, List.any_cons, List.filter_cons, fdRow, kind,
        e, hk, ih]
      by_cases k : ty.val = vnode.val <;> by_cases l : got.val = len.val <;>
        simp [k, l, hit, e, hl]

theorem darwinHolders (v : signals.os.View) (xs : Vec Std.I32) (path : Str)
    (vnode : Std.U32) (len : Std.I32) :
    ∃ result, darwin_holders v xs path vnode len = ok result ∧
      result.val = selectHolders cast (vnodeFiles v path vnode len) xs.val := by
  let f := darwin_holders_loop0.body v path vnode len
  have run := gather f (vnodeFiles v path vnode len) (by
    intro out; simp [f, darwin_holders_loop0.body, nextNil, Iterator, into_iter.IntoIter])
    (by
      intro pid rest b out room
      rw [fdSelection]
      by_cases pos : 0 < (v.capacity pid).val
      · obtain ⟨cap, capOk, capVal, valid⟩ := capacityGood _ pos
        obtain ⟨r, bytes, readOk, d, gotVal⟩ := byteCount (v.rows pid).2
        obtain ⟨x, hx, vx⟩ := UScalar.div_spec bytes (y := 8#usize) (by decide)
        obtain ⟨count, divided, value⟩ := UScalar.div_spec cap (y := 8#usize) (by decide)
        have h : ∀ fd,
            darwin_holders.closure.Insts.CoreOpsFunctionFnMutTupleShared1FdBool.call_mut vnode fd =
              ok (kind vnode fd, vnode) := by
          intro fd
          simp [darwin_holders.closure.Insts.CoreOpsFunctionFnMutTupleShared1FdBool.call_mut, kind]
        let entries := ((v.rows pid).1.take count.val).take x.val
        let rows := (entries.map fdRow).filter (kind vnode)
        have bound : rows.length ≤ Std.Usize.max := by
          apply (List.length_filter_le ..).trans
          unfold entries
          rw [List.length_map]
          exact (List.length_take_le ..).trans (by scalar_tac)
        obtain ⟨next, run, post⟩ := darwinFiles v path len pid out room rows bound
        refine ⟨next, ?_, ?_⟩
        · have okRows : signals.os.vector rows = ok (Vec.from rows bound) := by
            simp [signals.os.vector, bound]
          have good : 1 ≤ cap.val := by scalar_tac
          simp [-List.map_take, f, darwin_holders_loop0.body, nextCons, into_iter.IntoIter, Iterator,
            signals.os.capacity, capOk, good, signals.os.load, bind_ok, readOk, lift, d,
            signals.os.fd_size, divided, hx, signals.os.Descriptors.truncate, signals.os.Descriptors.iter, signals.os.Descriptors.filter,
            filtered darwin_holders.closure.Insts.CoreOpsFunctionFnMutTupleShared1FdBool vnode
              (kind vnode) h, IntoIteratorVec.into_iter]
          erw [okRows, bind_ok, run, bind_ok]
        · simpa [rows, entries, limitRows, List.take_take, value, capVal, vx, gotVal, Nat.min_comm] using post
      · refine ⟨out, ?_, by simp [limitRows, Int.toNat_eq_zero.mpr (le_of_not_gt pos)]⟩
        rcases lt_or_eq_of_le (le_of_not_gt pos) with h | h <;>
          simp [f, darwin_holders_loop0.body, nextCons, Iterator, into_iter.IntoIter, signals.os.capacity,
            Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from, h])
    xs.val xs.property (Vec.new Std.U32) (by simp [Vec.new])
  rw [Vec.val_from] at run
  simpa [darwin_holders, darwin_holders_loop0, IntoIteratorVec.into_iter, Iterator,
    into_iter.IntoIter, Vec.new, f] using run

end SignalProof

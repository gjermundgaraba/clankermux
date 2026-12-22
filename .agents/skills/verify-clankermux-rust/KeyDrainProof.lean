import KeyPrefixProof
import KeyShapeProof
open Aeneas Aeneas.Std Result key_scan
open V2.Client.KeyPrefix KeyPrefixProof

namespace KeyDrainProof
open alloc.vec

private abbrev drain := alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator Std.U8 alloc.alloc.Global

theorem collectAll (xs acc : List Std.U8) :
    FromIteratorVec.iterToList drain xs acc = ok (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => rw [FromIteratorVec.iterToList]; simp [drain,alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next]
  | cons x xs ih =>
    rw [FromIteratorVec.iterToList]
    simpa [drain,alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next] using ih (x::acc)

theorem drainBytes (v : Vec Std.U8) (n : Std.Usize) (valid : n.val ≤ v.val.length) :
    ∃ rest, key_scan.alloc.vec.Vec.drain alloc.alloc.Global
      (key_scan.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize) v ⟨n⟩ =
        ok (v.val.take n.val,rest) ∧ rest.val = v.val.drop n.val := by
  simp [key_scan.alloc.vec.Vec.drain,
    key_scan.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    key_scan.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound,valid]
  simp [Vec.val]

theorem allBytes (xs : List Std.U8) (bound : xs.length ≤ Std.Usize.max) :
    core.iter.traits.iterator.Iterator.collect.default drain
      (core.iter.traits.collect.FromIteratorVec Std.U8) xs = ok (Vec.from xs bound) := by
  have h := collectAll xs []
  simp [core.iter.traits.iterator.Iterator.collect.default,FromIteratorVec.from_iter,h,bound]

private theorem cutoff (s : Shell) (flush mode : Bool) :
    ∃ n, (if flush then ok (Vec.len s.pending)
          else complete_prefix (Vec.deref s.pending) mode) = ok n ∧
      n.val ≤ s.pending.val.length ∧
      splitInput flush mode (s.pending.val.map U8.bv) =
        ((s.pending.val.take n.val).map U8.bv,(s.pending.val.drop n.val).map U8.bv) := by
  cases flush
  · obtain ⟨n,call,size,valid⟩ := complete (Vec.deref s.pending) mode
    simp [Vec.deref,Vec.val] at valid size
    exact ⟨n,call,valid,by simp [splitInput,splitAt,size,Vec.val]⟩
  · exact ⟨_,rfl,by simp,by simp [splitInput]⟩

theorem drainInput (s : Shell) (flush mode : Bool) (now : Nat) :
    ∃ bytes next, Shell.split s flush mode now = ok (bytes,next) ∧
      splitInput flush mode (s.pending.val.map U8.bv) =
        (bytes.val.map U8.bv,next.pending.val.map U8.bv) ∧
      next.keys_at = deadline s.keys_at now (next.pending.val.map U8.bv) := by
  obtain ⟨n,call,valid,parts⟩ := cutoff s flush mode
  obtain ⟨rest,read,list⟩ := drainBytes s.pending n valid
  have bound : (s.pending.val.take n.val).length ≤ Std.Usize.max := by simp
  rw [Shell.split]
  simp only [call,bind_ok,read]
  refine ⟨Vec.from _ bound,⟨rest,deadline s.keys_at now (rest.val.map U8.bv)⟩,?_,?_,rfl⟩
  · cases h : s.keys_at <;>
      simp [allBytes _ bound,deadline,Vec.is_empty,core.option.Option.or_else,
        Shell.split.closure.Insts.CoreOpsFunctionFnOnceTupleOptionInstant.call_once,
        KEY_TIMEOUT,core.time.Duration.from_millis,
        std.time.Instant.Insts.CoreOpsArithAddDurationInstant.add] <;> split <;> rfl
  · simpa [list] using parts

theorem twoReads (start later : Nat) (mode : Bool) :
    let input : Shell := ⟨Vec.from [65#u8,226#u8,130#u8] (by scalar_tac),none⟩
    ∃ a wait more euro next,
      Shell.split input false mode start = ok (a,wait) ∧
      a.val.map U8.bv = [65] ∧ wait.pending.val.map U8.bv = [226,130] ∧
      wait.keys_at = some (start + 25000000) ∧
      more.val = wait.pending.val ++ [172#u8,27#u8] ∧
      Shell.split { wait with pending := more } false mode later = ok (euro,next) ∧
      euro.val.map U8.bv = [226,130,172] ∧ next.pending.val.map U8.bv = [27] ∧
      next.keys_at = wait.keys_at := by
  intro input
  obtain ⟨a,wait,first,parts,timer⟩ := drainInput input false mode start
  have one : splitInput false mode [65,226,130] = ([65],[226,130]) := by cases mode <;> decide +kernel
  simp only [input,Vec.from_val,List.map_cons,List.map_nil] at parts
  change splitInput false mode [65,226,130] = _ at parts
  rw [one,Prod.mk.injEq] at parts
  simp [← parts.2,input,deadline] at timer
  have size : wait.pending.val.length = 2 := by simpa using congrArg List.length parts.2.symm
  let more := Vec.from (wait.pending.val ++ [172#u8,27#u8]) (by simp [size]; scalar_tac)
  obtain ⟨euro,next,second,rest,saved⟩ := drainInput { wait with pending := more } false mode later
  have two : splitInput false mode [226,130,172,27] = ([226,130,172],[27]) := by cases mode <;> decide +kernel
  have bytes : more.val.map U8.bv = [226,130,172,27] := by
    simp only [more,Vec.from_val]
    rw [List.map_append,← parts.2]; rfl
  change splitInput false mode (more.val.map U8.bv) = _ at rest
  rw [bytes,two,Prod.mk.injEq] at rest
  refine ⟨a,wait,more,euro,next,first,parts.1.symm,parts.2.symm,timer,by simp [more],second,
    rest.1.symm,rest.2.symm,?_⟩
  rw [saved,← rest.2]
  change deadline wait.keys_at later [27] = wait.keys_at
  simp [timer,deadline]

open outer KeyShapeProof KeyScanProof V2.Client.Outer V2.Client.KeyScan V2.Client.KeyShape

theorem receive (s : Shell) (viewer : Expect) (flush : Bool)
    (before now after : Nat) (room : viewer.expected.items.length ≤ Std.Usize.max) :
    let current := live before (OuterProof.pending viewer)
    let waiting := live after current
    ∃ step bytes next units sent final,
      Expect.expects_string viewer before = ok (strings current,step) ∧
      Shell.split s flush (strings current) now = ok (bytes,next) ∧
      splitInput flush (strings current) (s.pending.val.map U8.bv) =
        (bytes.val.map U8.bv,next.pending.val.map U8.bv) ∧
      next.keys_at = deadline s.keys_at now (next.pending.val.map U8.bv) ∧
      Units recognize (strings waiting) (bytes.val.map U8.bv) units ∧
      Expect.filter step (Vec.deref bytes) (sensor classifyBytes (fun _ => after)) after = ok (sent,final) ∧
      (OuterProof.pending final,sent.val.map U8.bv) = filter waiting [] units := by
  obtain ⟨bytes,next,split,parts,timer⟩ :=
    drainInput s flush (strings (live before (OuterProof.pending viewer))) now
  have valid : (OuterProof.expired viewer before).expected.items.length ≤ Std.Usize.max :=
    (List.length_filter_le _ _).trans room
  obtain ⟨units,sent,final,parsed,call,_,result⟩ := filtering (OuterProof.expired viewer before)
    (Vec.deref bytes) after (fun _ => after) valid
  rw [(OuterProof.expire viewer before).2] at result parsed
  refine ⟨_,bytes,next,units,sent,final,OuterProof.expects viewer before,split,parts,timer,?_,call,result⟩
  simpa [Vec.deref,Vec.val] using parsed

end KeyDrainProof

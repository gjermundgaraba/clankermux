import Relock

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision

namespace Wait.Example

private def running (t : stream.Stream) : Session :=
  ⟨"test", none, none, 1, ⟨[],0#u64⟩, false, .Live ⟨t,⟨[],0⟩,0⟩⟩

private def stopped (t : stream.Stream) : Session :=
  { running t with body := .Parked ⟨2#u64,0#u64⟩, exited_at := some "ended" }

private def text (n : alloc.vec.Vec Std.U8) : Facts :=
  ⟨false, some (.Text n), none, false, none⟩

private def matched (value : String) (stop : Std.U64) : Outcome :=
  .Ok (.Fired ⟨.Matched,⟨stop,0#u64⟩,none,some ⟨value,0#u64⟩,none⟩)

def Relock (n : alloc.vec.Vec Std.U8) (value : String) (stop : Std.U64) : Prop :=
  ∃ s t w pass next,
    stream.Stream.new 2#usize 0#usize = ok s ∧
    s.append (Slice.from [65#u8,66#u8] (by scalar_tac)) = ok t ∧
    Waiter.new (text n) ⟨0#u64,0#u64⟩ = ok w ∧
    w.observe (running t) none = ok pass ∧
    w.resolve (running t) pass = ok (matched value stop, next) ∧
    w.resolve (stopped t) pass = ok (matched value 2#u64, next)

private theorem pair (n : alloc.vec.Vec Std.U8) (hitAtZero : V2.Wait.literal [65,66] (n.val.map byte) = some 0)
    (small : n.val.length = 1 ∨ n.val.length = 2) (value : String)
    (chars : V2.lossy ([65,66].take n.val.length) = value)
    (stop : Std.U64) (length : stop.val = n.val.length) : Relock n value stop := by
  obtain ⟨s,t,_,_,new,append,_⟩ := readWitness
  have reach := Reachable.append (.start new) append
  have positive : 0 < n.val.length := by omega
  obtain ⟨p, init, old⟩ := trackInitial 0#u64 n.val positive
  have zero : p.bytes.val.length = 0 := by
    obtain ⟨h,_,_,pending,eq⟩ := old
    have nil := congrArg V2.Wait.Window.bytes eq
    simp [V2.Wait.initial] at nil
    simp [pending.bytes, nil]
  let w : Waiter := ⟨text n, ⟨0#u64,0#u64⟩, 0#u64, 0#u64, p, 0⟩
  have initW : Waiter.new (text n) ⟨0#u64,0#u64⟩ = ok w := by
    simp [Waiter.new, w, init, tokio.time.instant.Instant.now]
  obtain ⟨start,bytes,found,q,read,selected,scan,result⟩ :=
    liveLiteral reach (by simp [UScalar.inBounds]) t.ring.splitAt ⟨0#u64,p⟩ n (by simp) old
      positive (by omega) (by simp [zero]; scalar_tac)
  have selectedAB : chunk start bytes = ⟨0,[65,66]⟩ :=
    Option.some.inj (selected.symm.trans (by rfl))
  rw [selectedAB] at result
  let o : Observation := ⟨some (start,bytes), .Ok (.Pending 1 none)⟩
  have read' : w.unscanned (running t) = ok (some (start,bytes)) := by
    rw [← read]
    simp [w, text, running, Waiter.unscanned, plain.decision.Session.live,
      plain.Search.unscanned, armed, plain.Session.live, withSplit,
      entry.core.option.Option.as_ref, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  have got : w.observe (running t) none = ok o := by
    obtain ⟨pos, current, _⟩ := liveCursor reach (by simp [UScalar.inBounds]) (running t) ⟨t,⟨[],0⟩,0⟩ rfl rfl
    have key : Keyed (running t).records := by simp [Keyed, ProgramProof.Keyed, asTable, running]
    rw [Waiter.observe, read', bind_ok, fallback _ _ key pos (some ⟨t,⟨[],0⟩,0⟩) _ current
      (by simp [running,plain.decision.Session.live])]
    simp [w, text, running, o, nextPrompt, fallbackRest, firstRecord, reason, timer, earlier, afterNs]
  cases found with
  | none =>
    have miss : V2.Wait.literal [65,66] (n.val.map byte) = none := result.1
    rw [hitAtZero] at miss
    contradiction
  | some z =>
    obtain ⟨i,j⟩ := z
    obtain ⟨d, a, b, first, size, offsets, _, viewEq, coords⟩ := result
    change V2.Wait.literal [65,66] (n.val.map byte) = some (d + i.val) at first
    rw [hitAtZero, Option.some.injEq] at first
    have skip : d = 0 := by omega
    have begin : i.val = 0 := by omega
    have finish : j.val = n.val.length := by omega
    subst d
    have span : a = 0#u64 ∧ b = stop := by
      rw [begin, finish] at coords
      change (a.val, b.val) = V2.Wait.locate ⟨2,.ground,[65,66],[0,1]⟩ (0+0) (0+n.val.length) at coords
      have endpoint : (a.val,b.val) = (0,n.val.length) := by
        rw [coords]; rcases small with h|h <;> rw [h] <;> rfl
      exact ⟨UScalar.eq_of_val_eq (congrArg Prod.fst endpoint),
        UScalar.eq_of_val_eq ((congrArg Prod.snd endpoint).trans length.symm)⟩
    change view q _ = ⟨2,.ground,[65,66],[0,1]⟩ at viewEq
    have contents : q.plain.bytes.val.map byte = [65,66] := congrArg V2.Wait.Window.bytes viewEq
    have fits : j.val ≤ q.plain.bytes.val.length := by
      have len := congrArg List.length contents
      simp only [List.length_map, List.length_cons, List.length_nil] at len
      omega
    obtain ⟨result, readText, eq⟩ := textSlice q.plain.bytes i j (by omega) fits
    rw [contents, begin, finish, List.drop_zero, Nat.sub_zero, chars] at eq
    subst result
    obtain ⟨pos,atPos,point⟩ := livePosition reach (running t) ⟨t,⟨[],0⟩,0⟩ rfl rfl b
    have same : pos = ⟨stop,0#u64⟩ := by
      have off : pos.offset.val = b.val := congrArg V2.Cursor.offset point
      have mark : pos.marker.val = 0 := congrArg V2.Cursor.marker point
      cases pos
      exact congrArg₂ StreamCursor.mk ((UScalar.eq_of_val_eq off).trans span.2) (UScalar.eq_of_val_eq mark)
    rw [same] at atPos
    have scanned : (search w).scan o.output = ok (some (i,j), armed q (.Text n)) := scan
    refine ⟨s,t,w,o,update w (armed q (.Text n)),new,append,initW,got,?_,?_⟩
    · rw [hit (show (running t).removed = false from rfl) scanned]
      simp only [positions, armed, offsets, bind_ok, readText, Aeneas.Std.uncurry, atPos, span.1]
      rfl
    · rw [hit (show (stopped t).removed = false from rfl) scanned]
      simp only [positions, armed, offsets, bind_ok, readText, Aeneas.Std.uncurry, span.1]
      rw [parkedPosition (show (stopped t).body = .Parked ⟨2#u64,0#u64⟩ from rfl)]
      simp [matched]

theorem relockAgreement :
    Relock ⟨Slice.from [65#u8,66#u8] (by scalar_tac)⟩ "AB" 2#u64 ∧
    (V2.Wait.locate ⟨2,.ground,[65,66],[0,1]⟩ 0 2).2 = 2 :=
  ⟨pair _ (by decide +kernel) (by right; rfl) _ (by decide +kernel) _ rfl, rfl⟩

theorem relockMismatch :
    Relock ⟨Slice.from [65#u8] (by scalar_tac)⟩ "A" 1#u64 ∧
    (V2.Wait.locate ⟨2,.ground,[65,66],[0,1]⟩ 0 1).2 ≠ 2 :=
  ⟨pair _ (by decide +kernel) (by left; rfl) _ (by decide +kernel) _ rfl, by decide +kernel⟩

end Wait.Example

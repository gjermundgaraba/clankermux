import Drain.Funs
open Aeneas Aeneas.Std Result ControlFlow V2.OutputLog drain

namespace OutputLog

def present (b : Bool) := if b then some () else none

abbrev Running := env.Trace × Std.U64 × Option env.File × env.Buffer × Std.Usize
abbrev Stopped := env.Trace × Std.U64 × Bool × Option env.File
abbrev Transition := Result (ControlFlow Running Stopped)

def trace (s : Drain) (ps : List Poll) (flushed pending : Bool) : env.Trace :=
  ⟨ps, flushed, pending, s.effects⟩

def Correct (s : Drain) (ps : List Poll) (flushed : Bool) (r : Transition) : Step → Prop
  | .stop failed => ∃ t offset, r = ok (.done (t, offset, failed, present s.log)) ∧
      offset.val = s.raw.length ∧ t.events = s.effects ∧ t.flushed = flushed
  | .more next => ∃ off since pending bytes,
      r = ok (.cont (trace next ps flushed pending, off, present next.log, ⟨65536, bytes⟩, since)) ∧
      off.val = next.raw.length ∧ since.val = next.budget ∧ next.budget < 262144

private theorem budget : PTY_READ_BUDGET = ok 262144#usize := by
  unfold PTY_READ_BUDGET
  have spec := UScalar.mul_spec (x := 256#usize) (y := 1024#usize) (by scalar_tac)
  cases eq : 256#usize * 1024#usize <;> simp [eq] at spec ⊢
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem add {ty : UScalarTy} (x y : UScalar ty)
    (fits : x.val + y.val ≤ UScalar.max ty) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have spec := UScalar.add_spec fits
  cases eq : x + y <;> simp [eq] at spec ⊢
  exact spec

private theorem data (s : Drain) (off : Std.U64) (since : Std.Usize) (pending : Bool)
    (bytes : List UInt8) (elapsed : Option Nat) (b : UInt8) (rest : List UInt8) (size : rest.length < 65536)
    (written : Bool) (ps : List Poll) (terminal : Option Std.U64) (managed flushed : Bool)
    (poll : (managed && elapsed.any (· ≥ 500000000)) = false)
    (count : off.val = s.raw.length) (used : since.val = s.budget) (left : s.budget < 262144)
    (room : s.raw.length + (rest.length + 1) ≤ Std.U64.max) :
    let p := Poll.mk elapsed (.data b rest size) written
    Correct s ps flushed
      (read_output_loop.body terminal () managed 500000000 (trace s (p :: ps) flushed pending)
        off (present s.log) ⟨65536, bytes⟩ since)
      (.more (chunk s (terminal.map UScalar.val) (b :: rest) written)) := by
  intro p
  let n := Std.Usize.ofNat (rest.length + 1) (by scalar_tac)
  have len : n.val = rest.length + 1 := by simp [n]
  have cast := UScalar.cast_inBounds_spec .U64 n (by scalar_tac)
  simp only [lift, WP.spec_ok] at cast
  obtain ⟨offset, increased, position⟩ := add off (UScalar.cast .U64 n) (by scalar_tac)
  obtain ⟨tally, summed, total⟩ := add since n (by scalar_tac)
  have get : env.Buffer.Insts.CoreOpsIndexIndexRangeToUsizeBytes.index ⟨65536, b :: rest⟩ ⟨n⟩ = ok (b :: rest) := by
    simp [env.Buffer.Insts.CoreOpsIndexIndexRangeToUsizeBytes.index, len]
  have amount : offset.val = s.raw.length + (rest.length + 1) := by omega
  have tallyVal : tally.val = s.budget + (rest.length + 1) := by omega
  unfold n at *
  simp [read_output_loop.body, p, env.Notify.expired, trace, List.head?_cons,
    Option.bind_some, bind_ok, env.Source.readable, env.Guard.try_io, lift,
    poll, Bool.false_eq_true, len, size,
    get, increased, summed, budget]
  cases live : s.log <;> cases terminal <;> cases written <;>
    simp [chunk, live, present, env.File.write_all, env.status, env.Shared.output,
      env.Shared.take_events, env.Trace.emit_all, env.Trace.yield_now,
      tallyVal] <;>
    (try split_ifs) <;> simp [Correct, trace, present, amount, tallyVal, used, left] <;> omega

private theorem one (s : Drain) (off : Std.U64) (since : Std.Usize) (pending : Bool)
    (bytes : List UInt8) (p : Poll) (ps : List Poll) (terminal : Option Std.U64) (managed flushed : Bool)
    (count : off.val = s.raw.length) (used : since.val = s.budget) (left : s.budget < 262144)
    (room : ∀ next, step s (terminal.map UScalar.val) managed p = .more next → next.raw.length ≤ Std.U64.max) :
    Correct s ps flushed
      (read_output_loop.body terminal () managed 500000000 (trace s (p :: ps) flushed pending)
        off (present s.log) ⟨65536, bytes⟩ since)
      (step s (terminal.map UScalar.val) managed p) := by
  have tag : read_discriminant (some 5#i32) = 1#isize := rfl
  obtain ⟨elapsed, read, written⟩ := p
  cases poll : managed && elapsed.any (· ≥ 500000000) with
  | true =>
    simp [Correct, step, poll, read_output_loop.body, env.Notify.expired, env.io.Error.timeout,
      trace, count]
  | false =>
    cases read with
    | data b rest size =>
      simp [step, poll] at room ⊢
      apply data _ _ _ _ _ _ _ _ size _ _ _ _ _ poll count used left
      simpa [chunkRaw] using room
    | _ =>
      cases terminal <;>
        simp [Correct, step, poll, read_output_loop.body, env.Notify.expired, trace,
          env.Source.readable, env.Guard.try_io, count, used, left, present, env.io.Error.kind,
          env.io.Error.raw_os_error, core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq,
          core.io.error.ErrorKind.read_discriminant, drain.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          global_simps, tag]

private theorem drainLoop (s : Drain) (off : Std.U64) (since : Std.Usize) (pending : Bool)
    (bytes : List UInt8) (ps : List Poll) (terminal : Option Std.U64) (managed flushed : Bool) (e : End)
    (count : off.val = s.raw.length) (used : since.val = s.budget) (left : s.budget < 262144)
    (room : e.raw.length ≤ Std.U64.max) (run : scan (terminal.map UScalar.val) managed flushed s ps = some e) :
    ∃ r t offset failed,
      read_output_loop (trace s ps flushed pending) terminal () managed off 500000000 (present s.log)
        ⟨65536, bytes⟩ since = ok (t, offset, failed, present r.log) ∧
      offset.val = r.raw.length ∧ t.events = r.effects ∧ t.flushed = flushed ∧
      finish r failed flushed = e := by
  induction ps generalizing s off since pending bytes with
  | nil => simp [scan] at run
  | cons p ps ih =>
    rw [scan] at run
    have turn := one s off since pending bytes p ps terminal managed flushed count used left (by
      intro next h
      rw [h] at run
      exact (prefixLength next (terminal.map UScalar.val) managed flushed ps e run).trans room)
    rw [read_output_loop, loop.eq_1]
    cases h : step s (terminal.map UScalar.val) managed p with
    | stop failed =>
      rw [h] at turn run
      obtain ⟨t, offset, done, position, seen, result⟩ := turn
      exact ⟨s, t, offset, failed, by simp [done], position, seen, result, Option.some.inj run⟩
    | more next =>
      rw [h] at turn run
      obtain ⟨off, since, pending, bytes, more, position, budget, small⟩ := turn
      simp only [more, bind_ok]
      exact ih next off since pending bytes position budget small run

private theorem buffer : 64#usize * 1024#usize = ok 65536#usize := by
  have spec := UScalar.mul_spec (x := 64#usize) (y := 1024#usize) (by scalar_tac)
  cases eq : 64#usize * 1024#usize <;> simp [eq] at spec ⊢
  exact UScalar.eq_of_val_eq (by scalar_tac)

theorem readOutput (ps : List Poll) (terminal : Option Std.U64) (managed logged flushed : Bool) (e : End)
    (room : e.raw.length ≤ Std.U64.max)
    (run : scan (terminal.map UScalar.val) managed flushed (start logged) ps = some e) :
    ∃ t off, read_output ⟨ps, flushed, false, []⟩ terminal () (present logged) managed =
      ok ((off, e.incomplete), t) ∧ off.val = e.raw.length ∧ t.events = e.effects := by
  obtain ⟨r, t, off, failed, call, count, seen, flush, rfl⟩ :=
    drainLoop (start logged) 0#u64 0#usize false [] ps terminal managed flushed e
      rfl rfl (by simp [start]) room run
  simp [start, trace] at call
  have init : env.Buffer.new 65536#usize = ok ⟨65536, []⟩ := by simp [env.Buffer.new]
  have duration : core.time.Duration.from_millis 500#u64 = ok 500000000 := rfl
  simp only [read_output, buffer, duration, init, bind_ok, call]
  cases live : r.log <;> cases flushed <;>
    simp [live, present, env.File.flush, env.status, finish, count, seen, flush]

end OutputLog

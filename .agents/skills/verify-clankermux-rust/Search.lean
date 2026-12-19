import Literal
import V2.Wait
open Aeneas Aeneas.Std Result entry entry.plain
namespace Wait

def byte (b : Std.U8) := b.val.toUInt8

theorem byteValue (b : Std.U8) : (byte b).toNat = b.val := by
  have bound : b.val < 256 := by scalar_tac
  simp [byte, Nat.mod_eq_of_lt bound]

def phase : vt.Vt → V2.EscapeState
  | .Ground => .ground
  | .Escape => .escape
  | .Intermediate => .intermediate
  | .Csi => .csi
  | .ControlString => .control
  | .ControlStringEscape => .controlEscape

def text : vt.Feed → Bool
  | .Text => true
  | _ => false

theorem phaseStep (state : vt.Vt) (b : Std.U8) :
    (phase state).step (byte b) =
      (text (vtStep state b).1, phase (vtStep state b).2) := by
  cases state <;> simp [phase, V2.EscapeState.step, V2.EscapeState.escapeByte,
    V2.EscapeState.intermediateByte, byteValue, vtStep, afterEscape, afterIntermediate]
  all_goals split_ifs <;> simp [text] <;> omega

theorem projects (v : vt.Vt) (start : Nat) (chunk : List Std.U8) :
    let r := filtered v start chunk
    V2.Wait.project (phase v) start (chunk.map byte) = (phase r.1, r.2.1.map byte, r.2.2) := by
  induction chunk generalizing v start with
  | nil => rfl
  | cons x xs ih =>
    have keep : V2.Wait.keep (byte x) = waitKeep x := by
      simp only [V2.Wait.keep, waitKeep, byteValue, decide_eq_decide]
      grind
    simp only [List.map_cons, V2.Wait.project, phaseStep, ih, keep, filtered]
    cases (vtStep v x).1 <;> simp [text, emits]
    by_cases valid : waitKeep x <;> simp [valid]

def chunk (start : Std.U64) (bytes : alloc.vec.Vec Std.U8) : V2.Wait.Chunk :=
  ⟨start.val, bytes.val.map byte⟩

theorem unscanned {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (w : Waiter) (n : Needle) :
    ∃ result, (armed w n).unscanned ⟨.Live ⟨withSplit s cut⟩⟩ = ok result ∧
      result.map (fun p => chunk p.1 p.2) =
        V2.Wait.unscanned w.scanned.val c.val (xs.map byte) := by
  let a := core.cmp.impls.OrdU64.max w.scanned s.start
  have av : a.val = max w.scanned.val (xs.length - c.val) := by
    rw [← (byteCursors r).2.1]
    simp [a, core.cmp.impls.OrdU64.max]
    split <;> omega
  have read := ownedRead r fits cut a core.num.U64.MAX
  have retained : (withSplit s cut).retained_start = ok s.start := rfl
  simp only [Search.unscanned, armed, entry.core.option.Option.as_ref, Session.live,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, retained, lift]
  split at read
  · refine ⟨none, ?_, ?_⟩
    · simp [a] at read
      simp [read,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [V2.Wait.unscanned, show xs.length < w.scanned.val by omega]
  · obtain ⟨v, read, suffix⟩ := read
    refine ⟨some (a, v), ?_, ?_⟩
    · simp [a] at read ⊢
      simp [read]
    · have cap : xs.length ≤ core.num.U64.MAX.val := by exact Nat.le_of_lt_succ fits
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at suffix
      simp [chunk, suffix, V2.Wait.unscanned, show w.scanned.val ≤ xs.length by omega,
        av, List.map_drop]

theorem noOutput (w : Search) (s : Session) (out : w.facts.output = none) (new) :
    w.unscanned s = ok none ∧ w.scan new = ok (none, w) := by
  simp [Search.unscanned, Search.scan, out, entry.core.option.Option.as_ref,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem noLive (w : Waiter) (n : Needle) (p : Parked) :
    (armed w n).unscanned ⟨.Parked p⟩ = ok none ∧
    (armed w n).scan none = (armed w n).scan (some (w.scanned, alloc.vec.Vec.new Std.U8)) := by
  simp [armed, Session.live, Search.unscanned, Search.scan, entry.core.option.Option.as_ref,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.unwrap_or,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem findRegex (f : regex.regex.bytes.Regex) (p : Plain) (n : Std.Usize)
    (bound : n.val ≤ p.bytes.val.length) :
    p.find (.Regex f) n = ok (f (p.bytes.val.map byte) (n.val - 65536), p) := by
  have h : REGEX_REACH = ok 65536#usize := by
    unfold REGEX_REACH
    have spec := UScalar.mul_spec (x := 64#usize) (y := 1024#usize) (by scalar_tac)
    cases eq : 64#usize * 1024#usize <;> simp [eq] at spec ⊢
    exact UScalar.eq_of_val_eq (by scalar_tac)
  simp only [Plain.find, h]
  cases hf : f (p.bytes.val.map byte) (n.val - 65536) <;>
    simp [regexFindAt, show n.val ≤ p.bytes.val.length + 65536 by omega, lift, core.num.Usize.saturating_sub, satVal, alloc.vec.Vec.deref,
      show (fun b : Std.U8 => b.val.toUInt8) = byte by rfl, hf, core.option.Option.map,
      Plain.find.closure_1.Insts.CoreOpsFunctionFnOnceTupleMatchPairUsizeUsize.call_once,
      regex.regex.bytes.Match.start, regex.regex.bytes.Match.end]

def view (w : Waiter) (xs : List Nat) : V2.Wait.Window :=
  ⟨w.scanned.val, phase w.plain.vt, w.plain.bytes.val.map byte, xs⟩

theorem startSearch (start : Std.U64) :
    ∃ p, Plain.Insts.CoreDefaultDefault.default = ok p ∧ Writer p [] start ∧
      view ⟨start, p⟩ [] = V2.Wait.initial start.val := by
  obtain ⟨p, init, ground, _, writer⟩ := emptyWriter start
  exact ⟨p, init, writer, by simp [view, V2.Wait.initial, ground, phase,
    List.eq_nil_of_length_eq_zero writer.size]⟩

theorem extend {w : Waiter} {xs} (valid : Writer w.plain xs w.scanned)
    (start : Std.U64) (bytes : alloc.vec.Vec Std.U8)
    (space : w.plain.bytes.val.length + bytes.val.length ≤ Std.Usize.max)
    (last : Std.U64) (total : last.val = start.val + bytes.val.length) :
    ∃ before q ys, w.scan start bytes = ok (before, q) ∧ Writer q.plain ys q.scanned ∧
      view q ys = V2.Wait.extend (view w xs) (chunk start bytes) ∧
      before.val ≤ q.plain.bytes.val.length ∧
      before.val = (if start.val = w.scanned.val then w.plain.bytes.val.length else 0) := by
  by_cases eq : start = w.scanned
  · subst start
    obtain ⟨before, q, scan, len, pos, vt, kept, _, writer⟩ :=
      contiguous valid bytes space last total
    refine ⟨before, q, _, scan, by rw [pos]; exact writer, ?_, by simp [kept, valid.size, len], by simp [valid.size, len]⟩
    simp [view, chunk, V2.Wait.extend, pos, total, vt, kept, projects]
  · have gap : start.val ≠ w.scanned.val := fun h => eq (UScalar.eq_of_val_eq h)
    obtain ⟨before, q, scan, zero, pos, vt, kept, _, writer⟩ := afterGap w start eq bytes last total
    refine ⟨before, q, _, scan, by rw [pos]; exact writer, ?_, by simp [zero], by simp [zero, gap]⟩
    simp [view, chunk, V2.Wait.extend, gap, V2.Wait.initial, pos, total, vt, kept,
      show V2.EscapeState.ground = phase .Ground by rfl, projects]

theorem compact {w : Waiter} {xs} (valid : Writer w.plain xs w.scanned) :
    ∃ p ys, w.plain.trim = ok p ∧ Writer p ys w.scanned ∧
      view ⟨w.scanned, p⟩ ys = V2.Wait.compact (view w xs) := by
  by_cases small : w.plain.bytes.val.length ≤ 262144
  · exact ⟨_, xs, belowLimit w.plain small, valid, by simp [view, V2.Wait.compact, small]⟩
  obtain ⟨p, done, ⟨bs, _, _, vt, _⟩, _, writer⟩ := trimText valid (by rw [← valid.size]; omega)
  refine ⟨p, _, done, writer, ?_⟩
  simp [view, V2.Wait.compact, small, bs, vt, List.map_drop, ← valid.size]

def endpoints (hit : regex.regex.bytes.Match) := (hit.1.val, hit.2.val)

private theorem regexCall (f : regex.regex.bytes.Regex) (w q : Waiter)
    (xs ys : List Nat) (start : Std.U64) (bytes : alloc.vec.Vec Std.U8) (before : Std.Usize)
    (eq : view q ys = V2.Wait.extend (view w xs) (chunk start bytes))
    (size : before.val = (if start.val = w.scanned.val then w.plain.bytes.val.length else 0)) :
    V2.Wait.regex (fun b n => (f b n).map endpoints) (view w xs) (chunk start bytes) =
      (f (q.plain.bytes.val.map byte) (before.val - 65536)).map endpoints := by
    unfold V2.Wait.regex
    rw [← eq, size]
    simp only [view, chunk, List.length_map]

theorem regexStep (f : regex.regex.bytes.Regex) {w : Waiter} {xs}
    (valid : Writer w.plain xs w.scanned) (start : Std.U64) (bytes : alloc.vec.Vec Std.U8)
    (space : w.plain.bytes.val.length + bytes.val.length ≤ Std.Usize.max)
    (last : Std.U64) (total : last.val = start.val + bytes.val.length) :
    let input := chunk start bytes
    let prior := view w xs
    let next := V2.Wait.extend prior input
    ∃ found q ys, (armed w (.Regex f)).scan (some (start, bytes)) = ok (found, armed q (.Regex f)) ∧
      found.map endpoints = V2.Wait.regex (fun b n => (f b n).map endpoints) prior input ∧
      Writer q.plain ys q.scanned ∧ view q ys = if found.isNone then V2.Wait.compact next else next := by
  dsimp only
  obtain ⟨before, q, ys, scan, writer, eq, span, size⟩ := extend valid start bytes space last total
  have call := regexCall f w q xs ys start bytes before eq size
  rw [scanLiteral, scan, bind_ok]
  simp only [findRegex f q.plain before span, bind_ok, call]
  generalize f (q.plain.bytes.val.map byte) (before.val - 65536) = found
  cases found with
  | some hit => exact ⟨some hit, q, ys, by simp, rfl, writer, by simp [eq]⟩
  | none =>
    obtain ⟨p, zs, done, keep, same⟩ := compact writer
    exact ⟨none, ⟨q.scanned,p⟩, zs, by simp [done], rfl, keep, by simp [same, eq]⟩

theorem locate {w : Waiter} {xs} (valid : Writer w.plain xs w.scanned)
    (i j : Std.Usize) (ordered : i.val ≤ j.val) (bound : j.val ≤ (view w xs).bytes.length) :
    ∃ start stop, w.resolve i j = ok (start, stop) ∧
      (start.val, stop.val) = V2.Wait.locate (view w xs) i.val j.val := by
  simp [view, valid.size] at bound
  obtain ⟨a,b,done,lo,hi⟩ := resolveOffsets valid.toMapped i j ordered bound (w := w)
  have convert (n : Nat) : raw xs n = V2.Wait.raw xs n := by
    unfold raw V2.Wait.raw
    split
    · rename_i h; simp [h]
    · rename_i h; simp [Nat.le_of_not_gt h]
  exact ⟨a,b,done, by simp [V2.Wait.locate, view, hi, lo, convert]; exact ⟨rfl, rfl⟩⟩

theorem firstLiteral (h n : List Std.U8) :
    V2.Wait.literal (h.map byte) (n.map byte) = first h n := by
  have lossless (x y : Std.U8) (eq : byte x = byte y) : x = y := by
    apply UScalar.eq_of_val_eq
    rw [← byteValue, ← byteValue, eq]
  simp only [V2.Wait.literal, first, List.length_map]
  apply List.find?_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, List.length_map,
    ← List.map_drop, ← List.map_take, List.map_inj_right lossless]

def tracks (w : Waiter) (needle : List Std.U8) (window : V2.Wait.Window) : Prop :=
  ∃ h xs d, Pending w needle h xs d ∧
    window = ⟨w.scanned.val, phase w.plain.vt, h.map byte, xs⟩

theorem trackInitial (start : Std.U64) (n : List Std.U8) (valid : 0 < n.length) :
    ∃ p, Plain.Insts.CoreDefaultDefault.default = ok p ∧
      tracks ⟨start,p⟩ n (V2.Wait.initial start.val) := by
  obtain ⟨p, init, ground, pending⟩ := beginSearch start n valid
  exact ⟨p, init, [], [], 0, pending, by simp [V2.Wait.initial, ground, phase]⟩

private theorem hitLocation (xs : List Nat) (d : Nat) {i j : Std.Usize} {last a b : Std.U64}
    (positive : i.val < j.val) (bound : d + j.val ≤ xs.length)
    (pair : MatchOffsets (xs.drop d) last i j a b) (state : V2.EscapeState) (bytes : List UInt8) :
    (a.val,b.val) = V2.Wait.locate ⟨last.val, state, bytes, xs⟩ (d + i.val) (d + j.val) := by
  have full : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have part : xs.drop d ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  obtain ⟨lo,hi⟩ := pair
  simp only [raw, ite_eq_right part, ite_eq_left positive, dite_eq_left (show i.val < (xs.drop d).length by
      rw [List.length_drop]; omega), dite_eq_left (show j.val - 1 < (xs.drop d).length by
      rw [List.length_drop]; omega)] at lo hi
  simp [V2.Wait.locate, V2.Wait.raw, positive, full, lo, hi,
    show d + i.val < xs.length by omega, show d + j.val - 1 < xs.length by omega,
    show d + (j.val - 1) = d + j.val - 1 by omega]

def LiteralResult (q : Waiter) (n : List Std.U8) (next : V2.Wait.Window)
    (found : Option (Std.Usize × Std.Usize)) :=
  match found with
  | none => V2.Wait.literal next.bytes (n.map byte) = none ∧ tracks q n next
  | some (i,j) =>
    ∃ d a b, V2.Wait.literal next.bytes (n.map byte) = some (d + i.val) ∧
      j.val = i.val + n.length ∧ q.resolve i j = ok (a,b) ∧
      Writer q.plain (next.offsets.drop d) q.scanned ∧
      view q (next.offsets.drop d) = {next with bytes := next.bytes.drop d, offsets := next.offsets.drop d} ∧
      (a.val,b.val) = V2.Wait.locate next (d + i.val) (d + j.val)

theorem continueLiteral {w prior} (n : alloc.vec.Vec Std.U8)
    (valid : 0 < n.val.length) (limit : n.val.length ≤ 131073) (old : tracks w n.val prior)
    (bytes : alloc.vec.Vec Std.U8) (last : Std.U64)
    (total : last.val = w.scanned.val + bytes.val.length)
    (space : w.plain.bytes.val.length + bytes.val.length < Std.Usize.max) :
    ∃ found q, (armed w (.Text n)).scan (some (w.scanned, bytes)) = ok (found, armed q (.Text n)) ∧
      LiteralResult q n.val (V2.Wait.extend prior (chunk w.scanned bytes)) found := by
  obtain ⟨h,xs,d,pending,rfl⟩ := old
  obtain ⟨found,q,scan,stop,vt,result⟩ := literalStep n valid limit pending bytes last total space
  refine ⟨found, q, scan, ?_⟩
  let r := filtered w.plain.vt w.scanned.val bytes.val
  have next : V2.Wait.extend ⟨w.scanned.val,phase w.plain.vt,h.map byte,xs⟩ (chunk w.scanned bytes) =
      ⟨last.val, phase r.1, (h ++ r.2.1).map byte, xs ++ r.2.2⟩ := by
    simp [V2.Wait.extend, chunk, projects, r, total]
  rw [next]
  cases found with
  | none =>
    obtain ⟨k, keep⟩ := result
    refine ⟨?_, _, _, k, keep, by rw [stop, vt]⟩
    simp only [firstLiteral, first, List.find?_eq_none, List.isPrefixOf_iff_prefix]
    exact fun i _ => keep.missed i
  | some hit =>
    obtain ⟨i,j⟩ := hit
    obtain ⟨firstHit,len,bound,kept,writer,a,b,resolve,range⟩ := result
    rw [List.length_drop] at bound
    refine ⟨d, a, b, ?_, len, resolve, writer, ?_, hitLocation _ d (by omega) ?_ range _ _⟩
    · rw [firstLiteral]; exact firstHit
    · simp [view, stop, vt, kept, List.map_drop, r]
    · omega

theorem searchLiteral {w prior} (n : alloc.vec.Vec Std.U8)
    (valid : 0 < n.val.length) (limit : n.val.length ≤ 131073) (old : tracks w n.val prior)
    (start : Std.U64) (bytes : alloc.vec.Vec Std.U8) (last : Std.U64)
    (total : last.val = start.val + bytes.val.length)
    (space : w.plain.bytes.val.length + bytes.val.length < Std.Usize.max) :
    ∃ found q, (armed w (.Text n)).scan (some (start, bytes)) = ok (found, armed q (.Text n)) ∧
      LiteralResult q n.val (V2.Wait.extend prior (chunk start bytes)) found := by
  by_cases eq : start = w.scanned
  · subst start; exact continueLiteral n valid limit old bytes last total space
  obtain ⟨p, init, ground, pending⟩ := beginSearch start n.val valid
  have fresh : tracks ⟨start,p⟩ n.val (V2.Wait.initial start.val) :=
    ⟨[], [], 0, pending, by simp [V2.Wait.initial, ground, phase]⟩
  obtain ⟨found, q, scan, result⟩ := continueLiteral n valid limit fresh bytes last total
    (by rw [pending.bytes]; simp; omega)
  have gap : start.val ≠ w.scanned.val := fun h => eq (UScalar.eq_of_val_eq h)
  obtain ⟨h,xs,d,_,rfl⟩ := old
  refine ⟨found,q,?_,?_⟩
  · rw [scanLiteral] at scan ⊢
    simpa only [Waiter.scan, bne_iff_ne, ite_eq_left eq, ite_eq_right (not_not.mpr (rfl : start = start)), init]
      using scan
  · simpa [V2.Wait.extend, chunk, gap, V2.Wait.initial] using result

theorem readReady {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (w : Waiter) (n : Needle)
    (current : w.scanned.val ≤ xs.length) :
    ∃ start bytes, (armed w n).unscanned ⟨.Live ⟨withSplit s cut⟩⟩ = ok (some (start, bytes)) ∧
      V2.Wait.unscanned w.scanned.val c.val (xs.map byte) = some (chunk start bytes) ∧
      (UScalar.ofNatCore xs.length fits).val = start.val + bytes.val.length ∧
      bytes.val.length ≤ c.val := by
  obtain ⟨result,read,eq⟩ := unscanned r fits cut w n
  cases result with
  | none => simp [V2.Wait.unscanned, current] at eq
  | some pair =>
    obtain ⟨start,bytes⟩ := pair
    refine ⟨start, bytes, read, eq.symm, ?_⟩
    simp [V2.Wait.unscanned, chunk, current] at eq
    rw [UScalar.ofNatCore_val_eq, eq.1]
    have len := congrArg List.length eq.2
    simp only [List.length_map, List.length_drop] at len
    omega

theorem liveRegex {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (w : Waiter) (f : regex.regex.bytes.Regex)
    (current : w.scanned.val ≤ xs.length) {pos} (valid : Writer w.plain pos w.scanned)
    (room : w.plain.bytes.val.length + c.val ≤ Std.Usize.max) :
    let prior := view w pos
    let search := armed w (.Regex f)
    ∃ start bytes found q ys,
      search.unscanned ⟨.Live ⟨withSplit s cut⟩⟩ = ok (some (start, bytes)) ∧
      V2.Wait.unscanned prior.scanned c.val (xs.map byte) = some (chunk start bytes) ∧
      search.scan (some (start, bytes)) = ok (found, armed q (.Regex f)) ∧
      found.map endpoints = V2.Wait.regex (fun b i => (f b i).map endpoints) prior (chunk start bytes) ∧
      Writer q.plain ys q.scanned ∧
      let next := V2.Wait.extend prior (chunk start bytes)
      view q ys = if found.isNone then V2.Wait.compact next else next := by
  obtain ⟨start,bytes,read,selected,total,len⟩ := readReady r fits cut w (.Regex f) current
  obtain ⟨found,q,ys,step⟩ := regexStep f valid start bytes (by omega) _ total
  exact ⟨start,bytes,found,q,ys,read,selected,step⟩

theorem liveLiteral {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (w : Waiter) (n : alloc.vec.Vec Std.U8)
    (current : w.scanned.val ≤ xs.length) {prior} (old : tracks w n.val prior)
    (valid : 0 < n.val.length) (limit : n.val.length ≤ 131073)
    (room : w.plain.bytes.val.length + c.val < Std.Usize.max) :
    let search := armed w (.Text n)
    ∃ start bytes found q,
      search.unscanned ⟨.Live ⟨withSplit s cut⟩⟩ = ok (some (start, bytes)) ∧
      V2.Wait.unscanned prior.scanned c.val (xs.map byte) = some (chunk start bytes) ∧
      search.scan (some (start, bytes)) = ok (found, armed q (.Text n)) ∧
      LiteralResult q n.val (V2.Wait.extend prior (chunk start bytes)) found := by
  obtain ⟨start,bytes,read,selected,total,len⟩ := readReady r fits cut w (.Text n) current
  obtain ⟨found,q,step⟩ := searchLiteral n valid limit old start bytes _ total (by omega)
  obtain ⟨_,_,_,_,rfl⟩ := old
  exact ⟨start,bytes,found,q,read,selected,step⟩

namespace Example

private def two : regex.regex.bytes.Regex :=
  fun bs start => if bs = [65,66] ∧ start = 0 then some (0#usize,2#usize) else none

theorem regexWitness :
    ∃ s t p start bytes q a b,
      stream.Stream.new 2#usize 0#usize = ok s ∧
      s.append (Slice.from [65#u8,66#u8] (by scalar_tac)) = ok t ∧
      Plain.Insts.CoreDefaultDefault.default = ok p ∧
      (armed ⟨0#u64,p⟩ (.Regex two)).unscanned ⟨.Live ⟨withSplit t 1⟩⟩ = ok (some (start,bytes)) ∧
      (armed ⟨0#u64,p⟩ (.Regex two)).scan (some (start,bytes)) =
        ok (some (0#usize,2#usize),armed q (.Regex two)) ∧
      q.resolve 0#usize 2#usize = ok (a,b) ∧ a.val = 0 ∧ b.val = 2 := by
  obtain ⟨s,t,_,_,new,append,_⟩ := readWitness
  obtain ⟨p,init,writer,initial⟩ := startSearch 0#u64
  obtain ⟨start,bytes,found,q,ys,read,selected,scan,hit,still,next⟩ :=
    liveRegex (.append (.start new) append) (by simp [UScalar.inBounds]) 1 ⟨0#u64,p⟩ two
      (by simp) writer (by simp [writer.size]; scalar_tac)
  rw [initial] at selected hit next
  have selectedAB : chunk start bytes = ⟨0,[65,66]⟩ :=
    Option.some.inj (selected.symm.trans (by rfl))
  rw [selectedAB] at hit next
  have pair : found = some (0#usize,2#usize) := by
    change found.map endpoints = some (0,2) at hit
    cases found with
    | none => contradiction
    | some pair =>
      obtain ⟨x,y⟩ := pair
      simp [endpoints] at hit
      exact congrArg some (Prod.ext (UScalar.eq_of_val_eq hit.1) (UScalar.eq_of_val_eq hit.2))
  rw [pair] at scan next
  change view q ys = ⟨2,.ground,[65,66],[0,1]⟩ at next
  obtain ⟨a,b,resolve,coords⟩ := locate (w := q) still 0#usize 2#usize (by simp) (by rw [next]; simp)
  rw [next] at coords
  exact ⟨s,t,p,start,bytes,q,a,b,new,append,init,read,scan,resolve,
    Prod.mk.inj (show (a.val,b.val) = (0,2) from coords)⟩

end Example
end Wait

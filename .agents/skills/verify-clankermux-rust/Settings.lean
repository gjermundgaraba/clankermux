import Conn
import V2.Discovery
import V2.Settings

open Aeneas Aeneas.Std Result
open Rendezvous

namespace Settings

def outcome : core.result.Result Std.U64 Unit → Option Nat
  | .Err _ => none
  | .Ok n => some n.val

def Matches (result : Result (core.result.Result Std.U64 Unit)) (expected : Option Nat) :=
  ∃ r, result = ok r ∧ outcome r = expected

private theorem alternatives {p : Prop} [Decidable p] {a b x y}
    (left : Matches a x) (right : Matches b y) :
    Matches (if p then a else b) (if p then x else y) := by
  split <;> assumption

theorem multiplier (u : String) (bound : u.toByteArray.size ≤ Std.U32.max) :
    Matches (gate.multiplier (toStr u bound)) (V2.Settings.multiplier u) := by
  simp only [gate.multiplier, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, RustString.toStr_inj,
    decide_eq_true_eq, V2.Settings.multiplier, ite_or]
  repeat' apply alternatives
  all_goals
    repeat erw [bind_ok]
    exact ⟨_, rfl, rfl⟩

private theorem threshold : gate.MAX_JSON_INTEGER = ok 9007199254740991#u64 := by
  unfold gate.MAX_JSON_INTEGER
  erw [bind_ok]
  rfl

private theorem product (a b : Std.U64) :
    Std.U64.checked_mul a b = if h : a.val * b.val < 2^64 then
      some (UScalar.ofNatCore (ty := .U64) _ h) else none := by
  unfold Std.U64.checked_mul core.num.checked_mul_UScalar UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, UScalarTy.numBits, decide_eq_true_eq]
  split <;> rfl

theorem checked (v : Std.U64) (u : String) (bound : u.toByteArray.size ≤ Std.U32.max) :
    Matches (gate.checked_size v (toStr u bound)) (V2.Settings.bytes Std.Usize.max v.val u) := by
  obtain ⟨scale, called, projected⟩ := multiplier u bound
  simp only [gate.checked_size, called, bind_ok, V2.Settings.bytes, ← projected, threshold]
  cases scale with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    refine ⟨.Err (), ?_, rfl⟩
    simp
  | Ok f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, product, outcome, Option.bind_eq_bind,
      Option.bind_some]
    split
    · rename_i fits
      simp only [lift, core.option.Option.ok_or_else, bind_ok]
      split
      · rename_i big
        have large : ¬ v.val * f.val < 2^53 := by scalar_tac
        simp only [large, false_and, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · rename_i small
        have admit : v.val * f.val < 2^53 := by scalar_tac
        simp only [admit, true_and, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
          core.num.tryFromUScalar]
        split
        · rename_i fitsWord
          have value := UScalar.cast_inBounds_spec .Usize (UScalar.ofNatCore (ty := .U64) _ fits) fitsWord
          simp only [lift, WP.spec_ok] at value
          simp only [bind_ok, core.result.Result.ok, gate.core.option.Option.is_none_or,
            gate.checked_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
            decide_eq_true_eq]
          split
          · rename_i eq
            have deny : ¬ v.val * f.val < Std.Usize.max := by scalar_tac
            rw [ite_eq_right deny]
            exact ⟨_, rfl, rfl⟩
          · rename_i ne
            have yes : v.val * f.val < Std.Usize.max := by scalar_tac
            rw [ite_eq_left yes]
            exact ⟨_, rfl, rfl⟩
        · rename_i large
          have deny : ¬ v.val * f.val < Std.Usize.max := by scalar_tac
          rw [ite_eq_right deny]
          refine ⟨.Err (), ?_, rfl⟩
          simp [core.result.Result.ok, gate.core.option.Option.is_none_or]
    · rename_i overflow
      have large : ¬ v.val * f.val < 2^53 := by omega
      simp only [large, false_and, ↓reduceIte]
      simp only [lift, bind_ok, core.option.Option.ok_or_else,
        gate.checked_size.closure.Insts.CoreOpsFunctionFnOnceTupleTuple.call_once,
        gate.checked_size.closure.Insts.CoreOpsFunctionFnMutTupleTuple.call_mut,
        gate.checked_size.closure.Insts.CoreOpsFunctionFnTupleTuple.call,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      refine ⟨.Err (), ?_, rfl⟩
      simp

open V2.Settings

abbrev width (cs : List Char) := (String.ofList cs).toByteArray.size

private theorem headWidth (c : Char) (cs : List Char) :
    width (c :: cs) = c.utf8Size + width cs := by
  simp only [width, String.size_toByteArray, String.ofList_cons, String.utf8ByteSize_append,
    String.utf8ByteSize_singleton]

private theorem subset {xs ys : List Char} (h : xs.Sublist ys) : width xs ≤ width ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons c _ ih => rw [headWidth]; omega
  | cons_cons c _ ih => rw [headWidth, headWidth]; omega

private theorem trims (xs : List Char) : (trim xs).Sublist xs := by
  have h := (List.dropWhile_sublist (l := (xs.dropWhile white).reverse) white).reverse
  rw [List.reverse_reverse] at h
  exact h.trans (List.dropWhile_sublist white)

private theorem ascii {c : Char} (h : c.isDigit) : c.utf8Size = 1 := by
  simp [Char.isDigit] at h
  have bound : c.val ≤ 127 := UInt32.le_trans h.2 (show (57:UInt32) ≤ 127 by decide)
  simp only [Char.utf8Size]
  exact ite_eq_left bound

private theorem digitsWidth (cs : List Char) : width (cs.takeWhile Char.isDigit) =
    (cs.takeWhile Char.isDigit).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases d : c.isDigit
    · rw [List.takeWhile_cons_of_pos d, headWidth, ascii d, ih, List.length_cons, Nat.add_comm]
    · rw [List.takeWhile_cons_of_neg d]
      rfl

private theorem total (s : String) (bound : s.toByteArray.size ≤ Std.U32.max) :
    (Slice.len (toStr s bound)).val = s.toByteArray.size := by
  simp [Slice.len, toStr, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, RustString.bytes]

abbrev predicate := gate.parse_byte_size.closure_1.Insts.CoreOpsFunctionFnMutTupleCharBool

private theorem index (cs : List Char) (n : Nat) (last : Std.Usize) (valid : last.val = n + width cs) :
    ∃ o, gate.search predicate cs () n = ok o ∧
      (o.getD last).val = n + (cs.takeWhile Char.isDigit).length := by
  induction cs generalizing n with
  | nil =>
    refine ⟨none, rfl, ?_⟩
    exact valid
  | cons c cs ih =>
    rw [headWidth] at valid
    simp only [gate.search, predicate,
      gate.parse_byte_size.closure_1.Insts.CoreOpsFunctionFnMutTupleCharBool.call_mut,
      gate.core.char.methods.Char.is_ascii_digit, bind_ok]
    by_cases d : c.isDigit
    · have hn : last.val = (n + c.utf8Size) + width cs := by omega
      obtain ⟨o, call, found⟩ := ih _ hn
      simp only [d, not_true_eq_false, List.takeWhile_cons_of_pos d, List.length_cons]
      refine ⟨o, call, ?_⟩
      rw [ascii d] at found
      omega
    · have hn : n ≤ Std.Usize.max := by scalar_tac
      simp only [d, hn, List.takeWhile_cons_of_neg d]
      exact ⟨_, rfl, rfl⟩

private theorem success {α β : Type} {x : α} {f : α → Result β} : (ok x >>= f) = f x := by simp

private theorem observation (cs : List Char) (bound : width cs ≤ Std.U32.max) :
    gate.asSlice cs = ok (toStr (String.ofList cs) bound) := by
  simp only [gate.asSlice, alloc.string.String.as_str, dite_eq_left bound]

private theorem partition (xs ys : List Char) :
    gate.split (xs ++ ys) (width xs) = ok (xs, ys) := by
  induction xs with
  | nil => rw [show width [] = 0 by rfl, gate.split]; rfl
  | cons c cs ih =>
    have h := Char.utf8Size_pos c
    rw [headWidth, List.cons_append]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show c.utf8Size + width cs ≠ 0 by omega)
    rw [hn, gate.split, ite_eq_right (by omega), show n + 1 - c.utf8Size = width cs by omega, ih]
    simp

private theorem pieces (cs : List Char) (bound : width cs ≤ Std.U32.max) :
    let ds := cs.takeWhile Char.isDigit
    let rest := cs.dropWhile Char.isDigit
    let endPos := Slice.len (toStr (String.ofList cs) bound)
    ∃ o, gate.find predicate (toStr (String.ofList cs) bound) () = ok o ∧
      gate.core.str.Str.split_at (toStr (String.ofList cs) bound) (o.getD endPos) =
        ok (toStr (String.ofList ds) ((subset (List.takeWhile_sublist _)).trans bound),
          toStr (String.ofList rest) ((subset (List.dropWhile_sublist _)).trans bound)) := by
  intro ds rest endPos
  obtain ⟨o, found, pos⟩ := index cs 0 endPos (by rw [Nat.zero_add]; exact total _ _)
  rw [Nat.zero_add, ← digitsWidth] at pos
  have joined : ds ++ rest = cs := List.takeWhile_append_dropWhile
  refine ⟨o, ?_, ?_⟩
  · simp only [gate.find, gate.text, bytesRoundtrip, success, String.toList_ofList, found]
  · have parts := partition ds rest
    rw [joined] at parts
    simp only [gate.core.str.Str.split_at, gate.text, bytesRoundtrip, success, String.toList_ofList, pos]
    rw [parts, success, observation _ ((subset (List.takeWhile_sublist _)).trans bound),
      observation _ ((subset (List.dropWhile_sublist _)).trans bound)]
    simp only [success]
    rfl

private theorem decimal (cs : List Char) :
    gate.decimal (cs.takeWhile Char.isDigit) = V2.Settings.decimal (cs.takeWhile Char.isDigit) := by
  have h := List.all_takeWhile (l := cs) (p := Char.isDigit)
  generalize cs.takeWhile Char.isDigit = ds at *
  cases ds with
  | nil => rfl
  | cons c cs =>
    unfold gate.decimal
    split
    · rename_i eq; cases eq; contradiction
    · simp [h]

private theorem lower (xs : List Char) :
    width (xs.map Char.toLower) = width xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, headWidth, headWidth, ih]
    suffices h : c.toLower.utf8Size = c.utf8Size from congrArg (· + width cs) h
    unfold Char.toLower
    split
    · rename_i h
      have first : c.val ≤ 127 := UInt32.le_trans h.2 (show 'Z'.val ≤ 127 by decide)
      have second : c.val + ('a'.val - 'A'.val) ≤ 127 := by
        have hi : c.toNat ≤ 90 := h.2
        change c.val + (32 : UInt32) ≤ (127 : UInt32)
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
        simp; omega
      simp only [Char.utf8Size]
      exact (ite_eq_left second).trans (ite_eq_left first).symm
    · rfl

theorem bytes (s : String) (bound : s.toByteArray.size ≤ Std.U32.max) :
    Matches (gate.parse_byte_size (toStr s bound)) (V2.Settings.parseSize Std.Usize.max s) := by
  let text := trim s.toList
  let unit := text.dropWhile Char.isDigit
  have small : width text ≤ Std.U32.max := (subset (trims _)).trans (by simpa using bound)
  have unitBound : width unit ≤ Std.U32.max := (subset (List.dropWhile_sublist _)).trans small
  have suffixBound : width (trim unit) ≤ Std.U32.max := (subset (trims _)).trans unitBound
  obtain ⟨o, search, splitAt⟩ := pieces text small
  unfold Matches V2.Settings.parseSize gate.parse_byte_size
  rw [gate.core.str.Str.trim, gate.text, bytesRoundtrip, success, observation text small, bind_ok, search, bind_ok,
    core.str.Str.len, bind_ok]
  simp only [lift, bind_ok]
  have fallback (v : Std.Usize) : core.option.Option.unwrap_or o v = o.getD v := by cases o <;> rfl
  rw [fallback, splitAt, bind_ok]
  simp [gate.core.str.Str.parse, gate.U64.Insts.CoreStrTraitsFromStrParseIntError.from_str,
    lexical, gate.text, bytesRoundtrip, decimal]
  have same : trim s.toList = text := rfl
  simp only [same]
  generalize heq : V2.Settings.decimal (text.takeWhile Char.isDigit) = n
  cases n with
  | none =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      gate.parse_byte_size.closure_2.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorTuple.call_once,
      gate.parse_byte_size.closure.Insts.CoreOpsFunctionFnTupleTuple.call,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, outcome]
  | some n =>
    by_cases fits : n < 18446744073709551616
    · have lowerBound : (String.ofList (trim unit)).toLower.toByteArray.size ≤ Std.U32.max := by
        have same' : (String.ofList (trim unit)).toLower =
            String.ofList ((trim unit).map Char.toLower) := by
          apply String.toList_inj.mp
          simp [String.toLower]
        rw [same']
        exact (lower _).le.trans suffixBound
      simp [fits, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        gate.core.str.Str.trim, gate.text, bytesRoundtrip, observation (trim (text.dropWhile Char.isDigit)) suffixBound,
        gate.alloc.str.Str.to_ascii_lowercase]
      rw [alloc.string.String.as_str, dite_eq_left lowerBound, bind_ok]
      exact checked _ _ _
    · simp [fits, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        gate.parse_byte_size.closure_2.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorTuple.call_once,
        gate.parse_byte_size.closure.Insts.CoreOpsFunctionFnTupleTuple.call,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, outcome]

theorem ring (u : String) (bound : u.toByteArray.size ≤ Std.U32.max) :
    Matches (gate.parse_ring_size (toStr u bound)) (V2.Settings.parseRing Std.Usize.max u) := by
  obtain ⟨r, called, projected⟩ := bytes u bound
  simp only [gate.parse_ring_size, called, bind_ok, V2.Settings.parseRing, ← projected]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    refine ⟨.Err (), ?_, rfl⟩
    simp
  | Ok n =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, outcome, Option.filter]
    split
    · rename_i zero
      subst n
      exact ⟨_, rfl, rfl⟩
    · rename_i ne
      have pos : n.val ≠ 0 := by scalar_tac
      simp [pos]
      exact ⟨_, rfl, rfl⟩

def options (r s g : Option Std.U64) : V2.Settings.Overrides :=
  ⟨r.map (·.val), s.map (·.val), g.map (·.val)⟩

theorem configure (c : gate.Config) (cli : String) (r s g : Option Std.U64) :
    ∃ out, gate.configure c cli r s g = ok out ∧ out.version = cli ∧
      limits out.limits = V2.Settings.apply (limits c.limits) (options r s g) := by
  cases r <;> cases s <;> cases g <;>
    simp only [gate.configure, lift, bind_ok, core.option.Option.unwrap_or] <;>
    exact ⟨_, rfl, rfl, rfl⟩

theorem defaults (version : String) :
    ∃ initial, gate.defaults version = ok initial ∧ initial.version = version ∧
      limits initial.limits = V2.Limits.defaults := by
  unfold gate.defaults gate.proto.limits.Limits.Insts.CoreDefaultDefault.default gate.proto.limits.MIB
  repeat erw [bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

def Supplied (parse : Str → Result (core.result.Result Std.U64 Unit)) (arg : Option Std.U64) :=
  ∀ n ∈ arg, ∃ (u : String) (bound : u.toByteArray.size ≤ Std.U32.max),
    parse (toStr u bound) = ok (.Ok n)

private theorem admittedSize {parse : Str → Result (core.result.Result Std.U64 Unit)}
    {model : Nat → String → Option Nat}
    (refines : ∀ u bound, Matches (parse (toStr u bound)) (model Std.Usize.max u))
    {arg} (supplied : Supplied parse arg) :
    ∀ n ∈ arg.map (·.val), ∃ u, model Std.Usize.max u = some n := by
  intro n hn
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨u, bound, parsed⟩ := supplied a ha
  obtain ⟨result, call, projected⟩ := refines u bound
  rw [parsed, ok.injEq] at call
  subst result
  exact ⟨u, projected.symm⟩

theorem admitted (r s g : Option Std.U64) (hr : Supplied gate.parse_ring_size r)
    (hs : Supplied gate.parse_byte_size s) :
    V2.Settings.Admitted Std.Usize.max (options r s g) := by
  refine ⟨admittedSize ring hr, admittedSize bytes hs, ?_⟩
  intro n hn
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hn
  scalar_tac

private theorem injective (a b : gate.proto.limits.Limits) (h : limits a = limits b) : a = b := by
  cases a
  cases b
  simp only [limits, V2.Limits.mk.injEq, gate.proto.limits.Limits.mk.injEq] at h ⊢
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  repeat' constructor <;> scalar_tac

def Advertised (config : gate.Config) (access : gate.Access) (id engine : String)
    (h : gate.proto.message.Hello) (bound : engine.toByteArray.size ≤ Std.U32.max) : Prop :=
  ∃ c w, gate.Connection.start access ⟨config, id⟩ = ok c ∧
    gate.Connection.deadline c c.registry.config.limits =
      ok (1000000 * config.limits.hello_timeout.val, true) ∧
    gate.Connection.impl.hello c (rawInput (some (V2.Payload.helloObject (hello h))))
      (.Ok h) (toStr engine bound) = ok (.Ok (.Welcome, 0#u32, w), {c with hello := some h}) ∧
    w.limits = config.limits ∧
    project w = V2.Connection.welcome (Admission.authority access)
      ⟨config.version, engine, id, limits config.limits⟩ ∧
    (V2.Payload.welcomeObject (project w)).field? "limits" =
      some (V2.Payload.limitsObject (limits config.limits)) ∧
    V2.Payload.frame .send .welcome (V2.Payload.welcomeObject (project w))

theorem library (config : gate.Config) (access : gate.Access) (id engine : String)
    (h : gate.proto.message.Hello) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (valid : h.version.val = V2.protocolVersion) (scope : Admission.small (Admission.authority access).scope) :
    Advertised config access id engine h bound := by
  obtain ⟨c, fresh, waiting, same, stored, _, _⟩ := initial access ⟨config, id⟩
  have noPeer : c.hello = none := by
    unfold stage at waiting
    split at waiting <;> simp_all
  obtain ⟨_, w, response, projected⟩ := welcome c h valid engine bound (same.symm ▸ scope)
  rw [same, server, stored] at projected
  refine ⟨c, w, fresh, ?_, response, ?_, projected, ?_, ?_⟩
  · simp [gate.Connection.deadline, core.time.Duration.from_millis, stored, noPeer]
  · exact injective _ _ (congrArg V2.Connection.Welcome.limits projected)
  · rw [projected, (V2.Payload.welcomeLimits _).1]
    rfl
  · rw [projected]
    apply V2.Payload.welcomeShape
    simp [V2.Payload.limitsFit, V2.Payload.limitValues, V2.Limits.rows, limits]
    repeat' constructor <;> scalar_tac

theorem serve (serverVersion cliVersion : String) (r s g : Option Std.U64) (access : gate.Access) (id engine : String)
    (h : gate.proto.message.Hello) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (valid : h.version.val = V2.protocolVersion) (scope : Admission.small (Admission.authority access).scope)
    (hr : Supplied gate.parse_ring_size r) (hs : Supplied gate.parse_byte_size s) :
    ∃ start out, gate.defaults serverVersion = ok start ∧ start.version = serverVersion ∧
      gate.configure start cliVersion r s g = ok out ∧ out.version = cliVersion ∧
      limits out.limits = V2.Settings.apply V2.Limits.defaults (options r s g) ∧
      V2.Settings.Established Std.Usize.max (limits out.limits) ∧
      Advertised out access id engine h bound := by
  obtain ⟨start, base, same, defaulted⟩ := defaults serverVersion
  obtain ⟨out, call, ver, configured⟩ := configure start cliVersion r s g
  rw [defaulted] at configured
  refine ⟨start, out, base, same, call, ver, configured, ?_, library out access id engine h bound valid scope⟩
  rw [configured]
  exact V2.Settings.establish (by scalar_tac) _ (admitted r s g hr hs)

theorem asymmetric :
    gate.parse_ring_size (toStr " 002 KiB ") = ok (.Ok 2048#u64) ∧
    gate.parse_byte_size (toStr "0") = ok (.Ok 0#u64) ∧
    ∃ start out, gate.defaults "server" = ok start ∧ start.version = "server" ∧
      gate.configure start "cli" (some 2048#u64) (some 0#u64) (some 7#u64) = ok out ∧
      out.version = "cli" ∧
      limits out.limits = { V2.Limits.defaults with ring := 2048, scrollback := 0, removeGrace := 7 } ∧
      Advertised out .Control "a" "vt" Example.peer (by simp [Std.U32.max_eq]; decide +kernel) := by
  have target : 2048 < Std.Usize.max := by scalar_tac
  have zero : 0 < Std.Usize.max := by scalar_tac
  have kib : " 002 KiB ".toByteArray.size ≤ Std.U32.max := by simp [Std.U32.max_eq]; decide +kernel
  have zeroByte : "0".toByteArray.size ≤ Std.U32.max := by simp [Std.U32.max_eq]; decide +kernel
  obtain ⟨r, call, result⟩ := ring " 002 KiB " kib
  obtain ⟨s, read, accepted⟩ := bytes "0" zeroByte
  have exactResult {n : Std.U64} {x : core.result.Result Std.U64 Unit} (h : outcome x = some n.val) :
      x = .Ok n := by
    cases x <;> simp [outcome] at h ⊢
    scalar_tac
  have rc : r = .Ok 2048#u64 := by
    apply exactResult
    rw [result]
    have parsed : lexical " 002 KiB " = some (2, "kib") := by decide +kernel
    simp [parseRing, parseSize, parsed, V2.Settings.bytes, V2.Settings.multiplier, target]
  have sc : s = .Ok 0#u64 := by
    apply exactResult
    rw [accepted]
    have parsed : lexical "0" = some (0, "") := by decide +kernel
    simp [parseSize, parsed, V2.Settings.bytes, V2.Settings.multiplier, zero]
  subst r s
  refine ⟨call, read, ?_⟩
  obtain ⟨start, out, base, sv, made, cv, same, _, advertised⟩ :=
    serve "server" "cli" (some 2048#u64) (some 0#u64) (some 7#u64) .Control "a" "vt" Example.peer
      (by simp [Std.U32.max_eq]; decide +kernel) rfl
      (by simp [Admission.authority, V2.Authority.scope, Admission.small])
      (by intro n hn; cases Option.some.inj hn; exact ⟨_, kib, call⟩)
      (by intro n hn; cases Option.some.inj hn; exact ⟨_, zeroByte, read⟩)
  exact ⟨_, _, base, sv, made, cv, same, advertised⟩

end Settings

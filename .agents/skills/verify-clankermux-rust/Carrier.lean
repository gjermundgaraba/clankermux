import Conn
import V2.Carrier
open Aeneas Aeneas.Std Result

namespace Carrier
open V2.Carrier

def access : V2.Authority → gate.Access
  | .control => .Control
  | .watch s => .Watch s
  | .interact s => .Interact s

theorem unixPeer (uid : Std.U32) (peer : core.result.Result Std.U32 Unit) :
    gate.unix uid peer = ok ((unix uid.val (match peer with | .Ok v => some v.val | .Err _ => none)).map access) := by
  cases peer with
  | Err _ => rfl
  | Ok cred =>
    simp [gate.unix, unix, access]
    by_cases h : cred = uid
    · simp [h]
    · simp [h, show cred.val ≠ uid.val from fun eq => h (UScalar.eq_of_val_eq eq)]

theorem localBind (loopback : Bool) : gate.listen loopback = ok loopback := by
  cases loopback <;> rfl

theorem scheme (s : String) (size : s.toByteArray.size ≤ Std.U32.max) :
    ∃ port, gate.default_port (toStr s size) = ok port ∧ port.map (·.val) = defaultPort s := by
  simp [gate.default_port, Str.Insts.CoreCmpPartialEqStr.eq, RustString.toStr_inj, defaultPort]
  repeat' first | split | simp_all

def decision (a : Option V2.Authority) : core.result.Result gate.Access Unit :=
  match a with
  | some selected => .Ok (access selected)
  | none => .Err ()

theorem modes (s : String) (size : s.toByteArray.size ≤ Std.U32.max) (scope : Option String) :
    gate.by_mode (toStr s size) scope = ok (decision (mode s scope)) := by
  simp only [gate.by_mode, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_eq_true_eq,
    RustString.toStr_inj, mode]
  cases scope <;> simp [core.option.Option.is_none] <;> repeat' first | split | rfl

theorem allowList (allow : List String) (value : Option String) :
    gate.origin value (value.any (allow.contains ·)) = ok (match browser allow value with
      | some a => .Ok (access a)
      | none => .Err (some (toStr "origin not allowed"))) := by
  unfold browser
  cases value <;> simp [gate.origin, core.option.Option.map, gate.core.option.Option.filter,
    gate.origin.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StringBool.call_once,
    gate.origin.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringAccess.call_once,
    gate.core.option.Option.ok_or]
  split <;> simp_all [access]


theorem one (v : String) (hv : v.toByteArray.size ≤ Std.U32.max) (parsed : core.result.Result String Unit)
    (noPair : parts v = none) :
    gate.proxy (some (.Ok (toStr v hv))) none none parsed = ok (decision (proxy [some v])) := by
  simp [proxy, parse, noPair, gate.proxy, gate.core.option.Option.ok_or, lift, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.is_some, modes]

theorem pair (v m id : String) (hv : v.toByteArray.size ≤ Std.U32.max)
    (hm : m.toByteArray.size ≤ Std.U32.max) (hi : id.toByteArray.size ≤ Std.U32.max)
    (split : parts v = some (m, id)) (parsed : core.result.Result String Unit)
    (canonical : parsed = .Ok id ↔ uuid id)
    (small : ∀ normalized, parsed = .Ok normalized → normalized.toByteArray.size ≤ Std.U32.max) :
    gate.proxy (some (.Ok (toStr v hv))) none (some (toStr m hm, toStr id hi)) parsed =
      ok (decision (proxy [some v])) := by
  cases parsed with
  | Err _ =>
    simp at canonical
    simp [proxy, parse, split, gate.proxy, gate.core.option.Option.ok_or, lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.option.Option.is_some,
      canonical, decision]
  | Ok normalized =>
    have bound := small normalized rfl
    simp only [core.result.Result.Ok.injEq] at canonical
    simp at bound
    simp [proxy, parse, split, gate.proxy, gate.core.option.Option.ok_or, lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.is_some, alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne,
      alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq, core.convert.IntoFrom.into,
      bound, RustString.toStr_inj, canonical, Rendezvous.bytesRoundtrip, modes]
    by_cases good : uuid id <;> simp [good, decision]

theorem more (first : Option (core.result.Result Str Unit)) (split : Option (Str × Str))
    (parsed : core.result.Result String Unit) :
    gate.proxy first (some ()) split parsed = ok (.Err ()) := by
  rcases first with (_ | (_ | _)) <;>
    simp [gate.proxy, gate.core.option.Option.ok_or, lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.option.Option.is_some]

theorem noValue (split : Option (Str × Str)) (parsed : core.result.Result String Unit) :
    gate.proxy none none split parsed = ok (.Err ()) ∧
    gate.proxy (some (.Err ())) none split parsed = ok (.Err ()) := by
  simp [gate.proxy, gate.core.option.Option.ok_or, lift, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open Rendezvous

theorem scopedWelcome (v m id : String) (hv : v.toByteArray.size ≤ Std.U32.max)
    (hm : m.toByteArray.size ≤ Std.U32.max) (hi : id.toByteArray.size ≤ Std.U32.max)
    (split : parts v = some (m, id)) (parsed : core.result.Result String Unit)
    (canonical : parsed = .Ok id ↔ uuid id)
    (small : ∀ normalized, parsed = .Ok normalized → normalized.toByteArray.size ≤ Std.U32.max)
    (a : V2.Authority) (grant : proxy [some v] = some a)
    (version incarnation engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (h : gate.proto.message.Hello) (protocol : h.version.val = V2.protocolVersion) :
    ∃ limits c w next,
      gate.proxy (some (.Ok (toStr v hv))) none (some (toStr m hm, toStr id hi)) parsed = ok (.Ok (access a)) ∧
      _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok limits ∧
      gate.Connection.start (access a) ⟨⟨version, fromWire limits⟩, incarnation⟩ = ok c ∧
      gate.upgrade_timeout c.registry.config.limits = ok (1000000 * V2.Limits.defaults.helloTimeout) ∧
      gate.Connection.deadline c c.registry.config.limits =
        ok (1000000 * V2.Limits.defaults.helloTimeout, true) ∧
      gate.Connection.impl.hello c (rawInput (some (V2.Payload.helloObject (hello h))))
        (.Ok h) (toStr engine bound) = ok (.Ok (.Welcome, 0#u32, w), next) ∧
      "session-scoped" ∈ (project w).capabilities ∧ Admission.authority next.access = a ∧
      ∀ r, Admission.bounded next r → ∃ out, next.admit r = ok out ∧
        (∀ forwarded, out = .Ok forwarded → forwarded = r) ∧
        Admission.decision out = V2.Access.admit a (Admission.observed next) (Admission.project r) := by
  have accepted := pair v m id hv hm hi split parsed canonical small
  rw [grant] at accepted
  obtain ⟨d, c, initial, start, _, _, _, permissions, fields, timer⟩ :=
    startDefaults (access a) version incarnation
  have authority : Admission.authority c.access = a := by rw [permissions]; cases a <;> rfl
  have scope := (requiresUUID v m id split a grant).2
  have sized : Admission.small (Admission.authority c.access).scope := by
    rw [authority, scope]; simpa [Admission.small] using hi
  obtain ⟨_, w, response, view⟩ := welcome c h protocol engine bound sized
  refine ⟨d, c, w, {c with hello := some h}, accepted, initial, start, ?_, timer,
    response, ?_, authority, ?_⟩
  · have time := congrArg V2.Limits.helloTimeout fields
    simp only [Rendezvous.limits] at time
    simp [gate.upgrade_timeout, core.time.Duration.from_millis, time]
  · rw [view, V2.Connection.scopeAdvertised, authority, scope]; rfl
  · intro r allowed
    rw [← authority]
    exact Admission.admit _ r allowed

def rawBind : gate.WsBind → WsBind
  | .Port p => .tailnet p.val
  | .Loopback (addr, _) => .loopback addr.val

def owned (s : Str) :=
  String.fromUTF8Lossy ⟨((Slice.val s).map (fun b => UInt8.ofNat b.val)).toArray⟩

theorem decoded (s : String) (small : s.toByteArray.size ≤ Std.U32.max) :
    owned (toStr s small) = s := by
  have roundtrip := Rendezvous.bytesRoundtrip s small
  rw [gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from, ok.injEq] at roundtrip
  exact roundtrip

def portSeen : core.result.Result Std.U16 Unit → Option Nat
  | .Ok p => some p.val
  | .Err _ => none

theorem number (s : Str) :
    ∃ p, gate.core.str.Str.parse gate.U16.Insts.CoreStrTraitsFromStrParseIntError s = ok p ∧
      portSeen p = port (owned s) := by
  have lexical (str : String) : port str = (gate.decimal str.toList).filter (· < 65536) := by
    unfold port gate.decimal
    cases h : str.toList with
    | nil => rfl
    | cons ch ds =>
      by_cases plus : ch = '+'
      · subst ch; cases valid : ds.all Char.isDigit <;> simp [valid]; rfl
      · cases hd : ch.isDigit <;> cases tail : ds.all Char.isDigit <;>
          simp [plus, List.all_cons, hd, tail]; rfl
  simp [gate.core.str.Str.parse, gate.U16.Insts.CoreStrTraitsFromStrParseIntError.from_str,
    gate.text, gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from, lexical, owned]
  generalize h : gate.decimal _ = x
  cases x with
  | none => exact ⟨_, rfl, rfl⟩
  | some n =>
    by_cases lt : n < 65536 <;> simp [lt] <;> simp [lt, portSeen, Option.filter, UScalar.ofNatCore_val_eq]

theorem bindRule (s : String) (bound : s.toByteArray.size ≤ Std.U32.max)
    (ip : core.result.Result (Std.U64 × Bool) Unit) :
    ∃ x, gate.parse_ws_bind (toStr s bound) ip = ok x ∧
      (match x with | .Ok v => some (rawBind v) | .Err _ => none) =
        wsBind (port s)
          (match ip with | .Ok (a, localOnly) => some (a.val, localOnly) | .Err _ => none) := by
  obtain ⟨p, actual, seen⟩ := number (toStr s bound)
  rw [decoded] at seen
  simp only [gate.parse_ws_bind, actual, bind_ok, ← seen]
  rcases p with (_|_) <;> rcases ip with (⟨_, _|_⟩ | _) <;> exact ⟨_, rfl, rfl⟩

theorem needs (tcp : Option Std.U16) (ws : Option gate.WsBind) (tls : Option Unit) :
    gate.needs_tailnet tcp ws tls =
      ok (requiresTailnet tcp.isSome (ws.map rawBind) tls.isSome) := by
  rcases tcp with (_|_) <;> rcases ws with (_ | (_|_)) <;> cases tls <;>
    simp [gate.needs_tailnet, core.option.Option.is_some, core.option.Option.is_none, requiresTailnet, rawBind]

theorem choose (ips : List (Std.U64 × Bool)) :
    ∃ addr, gate.address ((ips.find? Prod.snd).map Prod.fst) (ips.head?.map Prod.fst) = ok addr ∧
      addr.map (·.val) = address (ips.map fun (ip, v4) => (ip.val, v4)) := by
  simp only [gate.address, gate.core.option.Option.or, ok.injEq, exists_eq_left', address,
    List.find?_map, List.head?_map]
  simp only [Function.comp_def]
  cases ips.find? (fun x => x.2) <;> cases ips.head? <;> rfl

theorem messageLimit (i : Std.U64) :
    ∃ n, gate.message_ceiling i = ok n ∧ n.val = ceiling i.val Std.Usize.max := by
  simp only [gate.message_ceiling, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar]
  split
  · rename_i fits
    have value := UScalar.cast_inBounds_spec .Usize i fits
    simp only [lift, WP.spec_ok] at value
    rw [UScalar.max_USize_eq] at fits
    simp [core.result.Result.map_or,
      gate.message_ceiling.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,
      core.num.Usize.saturating_add, UScalar.saturating_add, gate.proto.frame.HEADER_LEN, ceiling,
      V2.headerLen, value, UScalar.max_USize_eq]
    unfold UScalar.val
    have top : Std.Usize.max < 2 ^ System.Platform.numBits := by
      rw [← Usize.max_succ_eq_pow]; exact Nat.lt_succ_self _
    simp [Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left _ _) top), min_comm]
  · rename_i big
    rw [UScalar.max_USize_eq] at big
    simp [core.result.Result.map_or, core.num.Usize.MAX, UScalar.ofNatCore_val_eq,
      ceiling, min_eq_right (show Std.Usize.max ≤ i.val + V2.headerLen by omega)]

theorem upgrade {S T : Type} (accepted : T)
    (result : core.result.Result (core.result.Result (S × gate.Access) Unit) Unit) :
    let view := upgraded accepted (match result with
      | .Ok (.Ok pair) => some (some pair)
      | .Ok (.Err _) => some none
      | .Err _ => none)
    gate.browser_ready result accepted = ok view ∧ gate.proxy_ready result accepted = ok view := by
  rcases result with ((⟨_,_⟩|_)|_) <;> simp [gate.browser_ready, gate.proxy_ready, upgraded]

open gate in
private theorem different (p : Std.U16) (port : Option Std.U16) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU16)
      (some p) port = ok (decide (some p.val ≠ port.map (·.val))) := by
  cases port with
  | none => simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some _ =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

def observed : core.result.Result gate.Origin Unit → Option (Origin Str)
  | .Ok .Null => some .opaqueNull
  | .Ok (.Named s h p) => some (.named s h (p.map (·.val)))
  | .Err _ => none

theorem normalization (s text : String) (bound : s.toByteArray.size ≤ Std.U32.max)
    (size : text.toByteArray.size ≤ Std.U32.max)
    (emptyScheme validScheme emptyHost forbidden : Bool) (host : Str)
    (bracket : Bool) (right : Option (Str × Str)) :
    ∃ out, gate.normalized (toStr text size) emptyScheme validScheme emptyHost forbidden
      (toStr s bound) host bracket right = ok out ∧ observed out =
      normalized (text == "null") emptyScheme validScheme emptyHost forbidden (toStr s bound)
        host (defaultPort s) bracket (right.map (fun (label, p) => (label, V2.Carrier.port (owned p)))) := by
  obtain ⟨port, actual, model⟩ := scheme s bound
  simp only [gate.normalized, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_eq_true_eq,
    RustString.toStr_inj, actual, normalized, beq_iff_eq]
  by_cases h : text = "null"
  · simp [h, observed]
  by_cases e : emptyScheme
  · simp [h, e, observed]
  by_cases v : validScheme
  · by_cases b : emptyHost
    · simp [h, e, v, b, observed]
    by_cases f : forbidden
    · simp [h, e, v, b, f, observed]
    rcases right with (_ | ⟨label, value⟩)
    · simp [h, e, v, b, f, observed]
    obtain ⟨parsed, actualPort, seen⟩ := number value
    cases parsed <;> cases bracket <;>
      simp [h, e, v, b, f, observed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, different, model, actualPort, ← seen, portSeen,
        core.result.Result.map_err,
        gate.normalized.closure.Insts.CoreOpsFunctionFnOnceTupleParseIntErrorTuple.call_once]
    split <;> simp_all
  · simp [h, e, v, observed]

end Carrier

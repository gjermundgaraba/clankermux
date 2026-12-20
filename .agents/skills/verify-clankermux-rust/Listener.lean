import Carrier
import V2.Listener

open Aeneas Aeneas.Std Result

namespace Carrier
open V2.Carrier

def path (value : Option (Std.U64 × Bool)) := value.map fun (i, empty) => (i.val, empty)

theorem socket (runtime : Option (Std.U64 × Bool)) :
    ∃ (root : Option Std.U64) (suffixPath : String) (small : suffixPath.toByteArray.size ≤ Std.U32.max),
      gate.socket_path runtime = ok (root, toStr suffixPath small) ∧
      (root.map (·.val), suffixPath) = V2.Carrier.socket (path runtime) := by
  rcases runtime with (_|⟨d,_|_⟩)
  · exact ⟨none, "sock", by simp [U32.max_eq]; decide +kernel, by simp [gate.socket_path, gate.core.option.Option.filter], rfl⟩
  · exact ⟨some d, "clankermux/sock", by simp [U32.max_eq]; decide +kernel,
      by simp [gate.socket_path, gate.core.option.Option.filter,
        gate.socket_path.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64BoolBool.call_once], rfl⟩
  · exact ⟨none, "sock", by simp [U32.max_eq]; decide +kernel,
      by simp [gate.socket_path, gate.core.option.Option.filter,
        gate.socket_path.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64BoolBool.call_once], rfl⟩

theorem modesRequested (parent : Option (Std.U64 × Bool)) :
    ∃ create socket,
      gate.parent_mode parent = ok create ∧ gate.socket_mode = ok socket ∧
      (create.map fun (id, mode) => (id.val, mode.val)) = directory (path parent) ∧
      socket.val = socketMode := by
  rcases parent with (_|⟨d,_|_⟩) <;>
    simp [gate.parent_mode, gate.socket_mode, gate.core.option.Option.filter, directory, directoryMode, path,
      gate.parent_mode.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64BoolBool.call_once, socketMode]

def files (pair : Option (Std.U64 × Std.U64)) := pair.map fun (c, k) => (c.val, k.val)

def target : gate.ListenerTarget → Address
  | .Tailnet ip port => .node ip.val port.val
  | .Loopback (addr, _) => .localHost addr.val

def chosen : core.result.Result (gate.ListenerTarget × gate.Cert) Unit → Option (Address × Certificate)
  | .Ok (address, cert) =>
    some (target address,
      match cert with
      | .Files (c, k) => .files c.val k.val
      | .Tailnet suffixPath => .domain suffixPath.val)
  | .Err _ => none

def supplied : core.result.Result Std.U64 Unit → Option Nat
  | .Ok x => some x.val
  | .Err _ => none

theorem proxyTarget (port : Option Std.U16) :
    ∃ out, gate.proxy_target port = ok out ∧
      out.map (fun (ip, p) => (ip.val.map (·.val), p.val)) =
        V2.Carrier.proxyTarget (port.map (·.val)) := by
  cases port <;> exact ⟨_, rfl, rfl⟩

theorem tcpTarget (tcp : Option Std.U16) (node : core.result.Result Std.U64 Unit) :
    ∃ out, gate.tcp_target tcp node = ok out ∧
      (match out with
        | .Ok addr => Except.ok (addr.map target)
        | .Err _ => Except.error ()) =
        V2.Carrier.tcpTarget (tcp.map (·.val)) (supplied node) := by
  cases tcp <;> cases node <;>
    simp [gate.tcp_target, gate.tailnet_addr, target, V2.Carrier.tcpTarget, supplied,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem certFiles (cert key : Option Std.U64) :
    ∃ pair, gate.tls_files cert key = ok pair ∧
      files pair = cert.bind (fun c => key.map (fun k => (c.val, k.val))) := by
  cases cert <;> cases key <;> exact ⟨_, rfl, rfl⟩

theorem listener (bind : gate.WsBind) (node domain : core.result.Result Std.U64 Unit)
    (pair : Option (Std.U64 × Std.U64)) :
    ∃ out, gate.tls_listener bind node pair domain = ok out ∧
      chosen out = tls (rawBind bind) (supplied node) (files pair) (supplied domain) := by
  rcases bind with (_|⟨_,_⟩) <;> cases node <;> cases domain <;> rcases pair with (_|⟨_,_⟩) <;>
    simp [gate.tls_listener, gate.tailnet_addr, target, chosen, tls, supplied, rawBind, files, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem relay (stdio : Bool) (command : Option gate.Command) (explicit : Option Std.U64)
    (env : Option (Std.U64 × Bool)) (fallback : Std.U64) :
    ∃ out, gate.relayed stdio command explicit env fallback = ok out ∧
      (match out with
       | .Ok o => Except.ok (o.map (·.val))
       | .Err _ => Except.error ()) =
         V2.Carrier.relay stdio command.isSome (explicit.map (·.val)) (path env) fallback.val := by
  cases stdio <;> rcases command with (_|(_|_)) <;>
    rcases env with (_|⟨_,_|_⟩) <;> cases explicit <;>
    simp [gate.relayed, V2.Carrier.relay, path, gate.core.option.Option.filter,
      gate.relayed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64BoolBool.call_once,
      gate.relayed.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairU64BoolU64.call_once,
      core.option.Option.map, gate.core.option.Option.or, core.option.Option.unwrap_or, lift]

theorem relayResult (forward flush : core.result.Result Unit Unit) :
    gate.relay_result forward flush =
      ok (match forward, flush with | .Ok _, .Ok _ => .Ok 0#i32 | _, _ => .Err ()) := by
  cases forward <;> cases flush <;>
    simp [gate.relay_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Carrier

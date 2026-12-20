import V2.Carrier

namespace V2.Carrier

def socket (runtime : Option (Nat × Bool)) : Option Nat × String :=
  match runtime with
  | some (dir, false) => (some dir, "clankermux/sock")
  | _ => (none, "sock")

def directoryMode := 448

def directory (parent : Option (Nat × Bool)) : Option (Nat × Nat) :=
  match parent with
  | some (dir, false) => some (dir, directoryMode)
  | _ => none

def socketMode := 384

inductive Transport where
  | unixSocket | tcp | ssh | webSocket
  deriving DecidableEq

def Transport.all : List Transport := [.unixSocket, .tcp, .ssh, .webSocket]

def Transport.barePort : Transport → Option Nat
  | .tcp => some 7437
  | .webSocket => some 7438
  | .unixSocket | .ssh => none

inductive Address where
  | node (ip port : Nat)
  | localHost (ip : Nat)

def proxyTarget (port : Option Nat) : Option (List Nat × Nat) :=
  port.map fun p => ([127, 0, 0, 1], p)

def tcpTarget (tcp node : Option Nat) : Except Unit (Option Address) :=
  match tcp with
  | none => .ok none
  | some port =>
    match node with
    | none => .error ()
    | some ip => .ok (some (.node ip port))

inductive Certificate where
  | files (cert key : Nat)
  | domain (name : Nat)

def tls (target : WsBind) (node : Option Nat)
    (files : Option (Nat × Nat)) (domain : Option Nat) : Option (Address × Certificate) := do
  let addr ← match target with
    | .loopback ip => some (.localHost ip)
    | .tailnet port => node.map (.node · port)
  let source ← match files with
    | some (cert, key) => some (.files cert key)
    | none => domain.map .domain
  return (addr, source)

theorem explicit (ip cert key : Nat) (domain : Option Nat) :
    tls (.loopback ip) none (some (cert, key)) domain =
      some (.localHost ip, .files cert key) := rfl

theorem needsAddress (port : Nat) (files : Option (Nat × Nat)) (domain : Option Nat) :
    tls (.tailnet port) none files domain = none := rfl

def relay (stdio command : Bool) (explicit : Option Nat) (env : Option (Nat × Bool))
    (fallback : Nat) : Except Unit (Option Nat) :=
  match stdio, command with
  | true, true | false, false => .error ()
  | false, true => .ok none
  | true, false =>
    let selected := match env with
      | some (path, false) => some path
      | _ => none
    .ok (some ((explicit <|> selected).getD fallback))

theorem override (path : Nat) (env : Option (Nat × Bool)) (fallback : Nat) :
    relay true false (some path) env fallback = .ok (some path) := rfl

theorem noCommand (path : Option Nat) (env : Option (Nat × Bool)) (fallback : Nat) :
    relay true true path env fallback = .error () := rfl

end V2.Carrier

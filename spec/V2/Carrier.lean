import V2.Connection
import V2.Settings

namespace V2.Carrier

def port (text : String) : Option Nat := do
  let digits := match text.toList with
    | '+' :: rest => rest
    | ds => ds
  if !digits.all Char.isDigit then none
  else (Settings.decimal digits).filter (· ≤ 65535)

theorem ports :
    port "+65535" = some 65535 ∧ port "65536" = none ∧ port "+" = none ∧ port "00" = some 0 ∧
    port "-0" = none ∧ port "1 " = none := by decide

def unix (self : Nat) (peer : Option Nat) : Option Authority :=
  if peer = some self then some .control else none

def browser (allow : List String) (normalized : Option String) : Option Authority :=
  if normalized.any (allow.contains ·) then some .control else none

theorem empty (normalized : Option String) : browser [] normalized = none := by
  cases normalized <;> simp [browser]

def defaultPort (scheme : String) : Option Nat :=
  if scheme = "http" ∨ scheme = "ws" then some 80
  else if scheme = "https" ∨ scheme = "wss" then some 443 else none

def mode (word : String) (scope : Option String) : Option Authority :=
  if word = "watch" then some (.watch scope)
  else if word = "interact" then some (.interact scope)
  else if word = "control" ∧ scope.isNone then some .control else none

def uuid (id : String) : Bool :=
  id.length == 36 && id.toList.zipIdx.all fun (c, i) =>
    if [8, 13, 18, 23].contains i then c == '-'
    else c.isDigit || ('a' ≤ c && c ≤ 'f')

def parts (value : String) : Option (String × String) :=
  let word := value.toList.takeWhile (· != ':')
  match value.toList.dropWhile (· != ':') with
  | _ :: rest => some (String.ofList word, String.ofList rest)
  | [] => none

def parse (value : String) : Option Authority :=
  match parts value with
  | none => mode value none
  | some (word, id) => if uuid id then mode word (some id) else none

def proxy : List (Option String) → Option Authority
  | [some value] => parse value
  | _ => none

theorem repeated (x y : Option String) (more : List (Option String)) :
    proxy (x :: y :: more) = none := by cases x <;> rfl

theorem noScopedControl (value : String) (word id : String) (pair : parts value = some (word, id)) :
    proxy [some value] ≠ some .control := by
  by_cases h : word = "watch" <;> by_cases i : word = "interact" <;> cases u : uuid id <;>
    simp [proxy, parse, pair, mode, h, i, u]

theorem requiresUUID (value : String) (word id : String) (pair : parts value = some (word, id))
    (a : Authority) (ok : proxy [some value] = some a) :
    uuid id ∧ a.scope = some id := by
  by_cases h : word = "watch" <;> by_cases i : word = "interact" <;> cases u : uuid id <;>
    simp [proxy, parse, pair, mode, h, i, u] at ok
  all_goals subst a; exact ⟨rfl, rfl⟩

inductive WsBind where
  | tailnet (port : Nat)
  | loopback (addr : Nat)
  deriving DecidableEq

def wsBind (port : Option Nat) (addr : Option (Nat × Bool)) : Option WsBind :=
  match port, addr with
  | some p, _ => some (.tailnet p)
  | none, some (ip, true) => some (.loopback ip)
  | none, _ => none

def requiresTailnet (tcp : Bool) (ws : Option WsBind) (tlsFiles : Bool) : Bool :=
  tcp || match ws with
    | none => false
    | some (.tailnet _) => true
    | some (.loopback _) => !tlsFiles

def address (ips : List (Nat × Bool)) : Option Nat :=
  ((ips.find? Prod.snd <|> ips.head?).map Prod.fst)

def ceiling (maxFrame usizeMax : Nat) := min (maxFrame + headerLen) usizeMax

theorem localTLS (ip : Nat) : requiresTailnet false (some (.loopback ip)) true = false := rfl

theorem tcpNeedsTailnet (ws : Option WsBind) (tls : Bool) :
    requiresTailnet true ws tls = true := rfl

inductive Origin (S : Type) where
  | opaqueNull
  | named (scheme host : S) (port : Option Nat)

def normalized {S : Type} (null emptyScheme validScheme emptyHost forbidden : Bool)
    (scheme host : S) (defaultPort : Option Nat)
    (bracket : Bool) (right : Option (S × Option Nat)) : Option (Origin S) :=
  if null then some .opaqueNull
  else if emptyScheme || !validScheme || emptyHost || forbidden then none
  else match right with
    | some (name, port) =>
      if bracket then some (.named scheme host none)
      else match port with
        | none => none
        | some p => some (.named scheme name (if some p = defaultPort then none else some p))
    | none => some (.named scheme host none)

def upgraded {Socket Instant A : Type} (accepted : Instant)
    (beforeDeadline : Option (Option (Socket × A))) : Option (Socket × Instant × A) :=
  beforeDeadline.join.map fun (socket, access) => (socket, accepted, access)

theorem timeout {Socket Instant A : Type} (t : Instant) :
    upgraded (Socket := Socket) (A := A) t none = none := rfl

end V2.Carrier

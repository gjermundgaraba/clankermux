import V2.Carrier

namespace V2.Carrier

def lower (s : String) : String := .ofList (s.toList.map Char.toLower)

def suffix (s : String) : Option (String × String) :=
  let rev := s.toList.reverse
  match rev.dropWhile (· != ':') with
  | [] => none
  | _ :: host => some (String.ofList host.reverse, .ofList (rev.takeWhile (· != ':')).reverse)

def hostPort (s : String) := (suffix s).map fun (host, raw) => (host, port raw)

structure Fields where
  scheme : String
  authority : String

def fields (text : String) : Fields :=
  match parts text with
  | some (scheme, rest) =>
    match rest.toList with
    | '/' :: '/' :: body =>
      ⟨lower scheme, lower (.ofList (if body.getLast? = some '/' then body.dropLast else body))⟩
    | _ => ⟨"", ""⟩
  | none => ⟨"", ""⟩

def Fields.legal (f : Fields) : Bool :=
  f.scheme.toList.all fun c => c.isAlphanum || ['+', '-', '.'].contains c

def Fields.forbidden (f : Fields) : Bool :=
  f.authority.toList.any (['/', '?', '#', '@'].contains ·)

def Fields.bracket (f : Fields) := f.authority.toList.getLast? == some ']'

def origin (text : String) : Option (Origin String) :=
  let f := fields text
  normalized (text == "null") f.scheme.isEmpty f.legal f.authority.isEmpty f.forbidden
    f.scheme f.authority (defaultPort f.scheme) f.bracket (hostPort f.authority)

def display : Origin String → String
  | .opaqueNull => "null"
  | .named scheme host none => scheme ++ "://" ++ host
  | .named scheme host (some p) => scheme ++ "://" ++ host ++ ":" ++ toString p

def authorize (allow : List String) (text : Option String) :=
  browser allow ((text.bind origin).map display)

theorem absent (allow : List String) : authorize allow none = none := rfl
theorem noOrigin (text : Option String) : authorize [] text = none := empty _

end V2.Carrier

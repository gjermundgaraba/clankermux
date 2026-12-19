import Lean.Environment

open System Lean

private def groups := ["wire", "json", "connection", "sessions", "events", "attachments", "client", "reads"]

private def requireThat (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private abbrev Links := List (String × String)

private def links (text : String) : IO Links := do
  let pieces := text.splitOn "]("
  (pieces.zip pieces.tail).mapM fun (before, after) => do
    let target := (after.takeWhile (· != ')')).toString
    requireThat (before.contains '[' && after.contains ')') s!"malformed link to {target}"
    return ((before.splitOn "[").getLast!, target)

private def headings (file : FilePath) : IO (List String) := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  return (lines.filter (·.startsWith "#")).map fun line =>
    let title := (line.dropWhile (· == '#')).trimAscii.toString.toLower
    (String.ofList <| title.toList.filter fun c => c.isAlphanum || " -_".contains c).replace " " "-"

private def auditNames (out : FilePath) : IO (List String) := do
  let mut names := []
  for file in ← out.readDir do
    if file.path.extension == some "audit" then
      for line in (← IO.FS.readFile file.path).splitOn "\n" do
        if let name :: _ :: _ := line.splitOn "' " then names := (name.drop 1).toString :: names
  return names

private def declarations (out : FilePath) (audit : Option (List String)) (rust : Bool)
    (refs : Links) : IO Unit := do
  let root := if rust then "../../.agents/skills/verify-clankermux-rust/" else "../V2/"
  for (label, path) in refs do
    if !path.endsWith ".lean" then continue
    requireThat (path.startsWith root) s!"expected a declaration in {root}, got {path}"
    if rust && audit.isNone then continue
    let module := (if rust then out else out / "V2") / (path.drop root.length).toString
    let file := module.withExtension "olean"
    let mut parts := #[file]
    if ← (file.addExtension "private").pathExists then
      parts := #[file, file.addExtension "server", file.addExtension "private"]
    let some (data, _) := (← readModuleDataParts parts).back? | unreachable!
    for item in label.splitOn "," do
      let name := item.trimAscii.toString.replace "`" ""
      let some decl := data.constants.find? (·.name.toString == name)
        | throw (IO.userError s!"{path} does not declare {name}")
      requireThat (!rust || decl.isTheorem) s!"{name} is not a Rust theorem"
      if let some names := audit then
        requireThat (!decl.isTheorem || names.contains name) s!"{name} was not audited"

private def checkRow (out : FilePath) (audit : Option (List String)) (row : String) : IO Unit := do
  let ["", contract, law, rust, evidence, ""] := (row.splitOn "|").map (·.trimAscii.toString)
    | throw (IO.userError s!"expected four columns: {row}")
  requireThat (![contract, law, rust, evidence].contains "") s!"empty cell: {row}"
  let laws ← links law
  let roots ← links rust
  let modeled := laws.any (·.2.endsWith ".lean")
  let proved := roots.any (·.2.endsWith ".lean")
  let openRust := rust.startsWith "Open:"
  requireThat (modeled || law == "Open") s!"{contract}: missing Lean declaration"
  requireThat (proved == (modeled && !openRust)) s!"{contract}: expected a Rust theorem or an explicit gap"
  if proved then
    requireThat (roots.any fun (_, path) =>
      path.startsWith "../../crates/" && path.contains "/src/" && path.endsWith ".rs" &&
      !path.contains "/tests/" && !path.endsWith "/tests.rs")
      s!"{contract}: missing Rust source"
  declarations out audit false laws
  declarations out audit true roots

private def files (dir : FilePath) (ext : String) : IO (List String) := do
  return (← dir.readDir).toList.filterMap fun entry =>
    if entry.path.extension == some ext then some entry.fileName else none

def main (args : List String) : IO Unit := do
  let output :: mode :: exports := args | throw (IO.userError "expected compiled modules and exports or --audit")
  let out := FilePath.mk output
  let audit ← if mode == "--audit" then some <$> auditNames out else pure none
  let pages := groups.map (· ++ ".md")
  let mut indexed := []
  let mut anchors := []
  let mut linked := []
  requireThat ((← files "coverage" "md").mergeSort == pages.mergeSort) "unexpected coverage groups"
  for file in "README.md" :: pages.map ("coverage/" ++ ·) do
    let dir := (FilePath.mk file).parent.getD "."
    let doc ← IO.FS.readFile file
    let lines := (doc.splitOn "\n").map (·.trimAscii.toString)
    let row := fun (line : String) => line.startsWith "|" || line.endsWith "|"
    let (table, rest) := (lines.dropWhile (!row ·)).span (·.contains '|')
    requireThat (!rest.any row) s!"{file}: disconnected contract row"
    let header :: separator :: rows := table | throw (IO.userError s!"{file}: missing contract table")
    let index := file == "README.md"
    let titles := if index then "| Contract | Where to look |"
      else "| Contract | Lean law | Rust root → proof + bounds | Observations and gaps |"
    let rule := if index then "| --- | --- |" else "| --- | --- | --- | --- |"
    requireThat (header == titles && separator == rule && !rows.isEmpty) s!"{file}: malformed contract table"
    if index then
      for row in rows do
        let ["", label, _, ""] := row.splitOn "|" | throw (IO.userError s!"expected index row: {row}")
        let [(_, page)] ← links label | throw (IO.userError s!"expected group link: {row}")
        indexed := page :: indexed
    else
      for row in rows do checkRow out audit row
    for (_, ref) in ← links doc do
      let target :: rest := ref.splitOn "#" | unreachable!
      let path := dir / target
      requireThat ((← path.pathExists) && !(← path.isDir)) s!"{file}: missing {target}"
      if let anchor :: _ := rest then
        requireThat ((← headings path).contains anchor) s!"{file}: missing {ref}"
        if target == "../../PROTOCOL.md" then anchors := anchor :: anchors
      if target.endsWith ".json" && target.contains "V2/" then
        linked := path.fileName.get! :: linked
  requireThat (indexed.mergeSort == (pages.map ("coverage/" ++ ·)).mergeSort) "check coverage links in README"
  for anchor in ← headings "../PROTOCOL.md" do
    requireThat (anchors.contains anchor) s!"missing protocol heading: {anchor}"
  if audit.isNone then
    let fresh := (← files mode "json").mergeSort
    requireThat (fresh == (exports.map (· ++ ".json")).mergeSort) s!"expected comparisons for {fresh}"
    requireThat (fresh == linked.eraseDups.mergeSort && fresh == (← files "V2" "json").mergeSort)
      s!"expected links and committed JSON for {fresh}"

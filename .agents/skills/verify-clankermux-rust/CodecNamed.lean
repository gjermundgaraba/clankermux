import Named.Funs
import CodecIssued
open Aeneas Aeneas.Std Result

namespace CatalogQuery
abbrev Row := named.MethodInfo

def seek (title : Str) : List Row → Result (Option Row)
  | [] => ok none
  | row::rows => Std.bind (named.predicate row title) fun yes =>
    if yes then ok (some row) else seek title rows

theorem predicate (row : Row) (bound : row.name.toByteArray.size ≤ Std.U32.max)
    (title : String) (fits : title.toByteArray.size ≤ Std.U32.max) :
    named.predicate row (toStr title fits) = ok (row.name == title) := by
  have small : row.name.utf8ByteSize ≤ Std.U32.max := by simpa using bound
  simp [named.predicate, named.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,
    alloc.string.String.as_str, small, Str.Insts.CoreCmpPartialEqStr.eq,
    RustString.toStr_inj]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem firstMatch (rows : List Row) (small : ∀ row ∈ rows, row.name.toByteArray.size ≤ Std.U32.max)
    (title : String) (fits : title.toByteArray.size ≤ Std.U32.max) :
    seek (toStr title fits) rows = ok (rows.find? (fun row => row.name == title)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have h := predicate row (small row (by simp)) title fits
    have recurred := ih (fun r mem => small r (by simp [mem]))
    simp only [seek, h, bind_ok, List.find?_cons]
    cases yes : row.name == title <;> simp [recurred]

def names (rows : List Row) : Prop :=
  ∀ title, (∃ r ∈ rows, r.name = title) ↔ ∃ m : V2.Method, m.name = title

def fits (rows : List Row) := ∀ r ∈ rows, r.name.toByteArray.size ≤ Std.U32.max

theorem matched (rows : List Row) (catalog : names rows) (small : fits rows)
    (title : String) (h : title.toByteArray.size ≤ Std.U32.max) :
    ∃ hit, seek (toStr title h) rows = ok hit ∧
      hit.isSome = (V2.Method.parse title).isSome ∧
      ∀ row ∈ hit, row.name = title := by
  refine ⟨_, firstMatch rows small title h, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [List.find?_isSome]
    simp only [beq_iff_eq, catalog title, Option.isSome_iff_exists]
    exact exists_congr fun m => (V2.Method.parse_iff title m).symm
  · intro r selected
    exact eq_of_beq (List.find?_some (p := fun row : Row => row.name == title) selected)

theorem carry (hit : Option Row) : named.describe hit = ok hit := by
  cases hit <;> simp [named.describe, named.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

def sent (title : Option String) := title.toList.map fun s => ("method", V2.Json.str s)

theorem sender (title : Option String) :
    Producer.produced (codec.DescribeParams.Insts.CodecEncode.serialize ⟨title⟩ ()) (.obj (sent title)) ∧
    V2.Payload.params .send .describe (.obj (sent title)) ∧
    V2.Param.describe (sent title) = some title := by
  refine ⟨Producer.query _, ?_, ?_⟩
  · change V2.Payload.Shape.accepts .send
      (.named "DescribeParams" (.record false [⟨"method", .nullAsAbsent, .text⟩])) (.obj (sent title)) = true
    cases title <;> simp [sent, V2.Payload.Shape.accepts, V2.Payload.Presence.accepts, V2.Payload.knownKeys]
  · cases title <;> rfl

theorem nullInput :
    V2.Param.describe [("method", .null)] = some none ∧
    V2.Payload.params .receive .describe (.obj [("method",.null)]) ∧
    ¬ V2.Payload.params .send .describe (.obj [("method",.null)]) := by
  refine ⟨rfl, ?_, ?_⟩
  · change V2.Payload.Shape.accepts .receive
      (.named "DescribeParams" (.record false [⟨"method", .nullAsAbsent, .text⟩]))
      (V2.Json.obj [("method", .null)]).collapse = true
    have reduced : (V2.Json.obj [("method", .null)]).collapse = .obj [("method", .null)] := by
      simp [V2.Json.collapse]; rfl
    rw [reduced]
    simp [V2.Payload.Shape.accepts, V2.Payload.Presence.accepts, V2.Payload.knownKeys]
  · change ¬ V2.Payload.Shape.accepts .send
      (.named "DescribeParams" (.record false [⟨"method", .nullAsAbsent, .text⟩]))
      (.obj [("method", .null)]) = true
    simp [V2.Payload.Shape.accepts, V2.Payload.Presence.accepts, V2.Payload.knownKeys]

def select (rows : List Row) (title : Option String)
    (small : Admission.small title) : Result (Option Row) :=
  match title with
  | none => ok none
  | some t => do
    let hit ← seek (toStr t (small t rfl)) rows
    named.describe hit

theorem hit (rows : List Row) (catalog : names rows) (bound : fits rows)
    (title : Option String) (small : Admission.small title) :
    ∃ row, select rows title small = ok row ∧
      (∀ r ∈ row, r ∈ rows ∧ title = some r.name) ∧
      ∀ t ∈ title, row.isSome = (V2.Method.parse t).isSome := by
  cases title with
  | none => exact ⟨none,rfl,by simp,by simp⟩
  | some t =>
    obtain ⟨r,found,known,same⟩ := matched rows catalog bound t (small t rfl)
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [select,found,bind_ok,carry]
    · intro a mem
      have inRows := firstMatch rows bound t (small t rfl)
      rw [found] at inRows
      simp only [Result.ok.injEq] at inRows
      exact ⟨List.mem_of_find?_eq_some (inRows.symm.trans mem),
        congrArg some (same a mem).symm⟩
    · simpa using known

open Codec

def attempt {T : Type} (id : Std.I64) (enc : T → V2.Json) : V2.Dispatch.Action T → Prop
  | .reply r =>
    let size := (V2.Payload.replyObject id.val (enc r)).bytes
    ∀ w : gate.Writer, Budget.Encoded w.reply size →
      (size > w.max_frame.val → Budget.Encoded w.error (Budget.oversizeError id.val).bytes) →
      ∃ out, gate.Writer.impl.reply w id r = ok out ∧
        Budget.disposition out = some (V2.Writing.reply w.max_frame.val size id.val r)
  | .reject e => e.code = .invalidRequest ∧ errorAttempt id .InvalidRequest .InvalidRequest e.message
  | _ => False

private theorem reply {T : Type} (id : Std.I64) (enc : T → V2.Json) (r : T) :
    attempt id enc (.reply r) := by
  rw [attempt]
  exact fun w frame error => Budget.reports w id r frame error

private theorem attempts {T : Type} (id : Std.I64) (enc : T → V2.Json)
    (p : gate.proto.catalog.DescribeParams) (a : gate.Answers T) (action : V2.Dispatch.Action T)
    (h : Operation.describeAction p a action) : attempt id enc action := by
  rcases p with ⟨_|title⟩
  · change action = .reply a.catalog at h
    rw [h]
    exact reply _ _ _
  · unfold Operation.describeAction at h
    simp only at h
    cases found : V2.Payload.describe title with
    | none =>
      rw [found] at h
      change action = .reject _ at h
      rw [h]
      exact ⟨rfl,rejectionWriter _ _ _ rfl _⟩
    | some names =>
      rw [found] at h
      obtain ⟨_,body,_,_,same,_⟩ := h
      rw [same]
      exact reply _ _ body

theorem issued {T : Type} (id : Std.I64) (es : Entries) (fields : V2.Param.Fields)
    (rep : Rep es fields) (bounded : Fits es) (diagnostic : Failure → String) (d : gate.Decoded)
    (title : Option String) (good : V2.Param.describe fields = some title) (small : Admission.small title)
    (rows : List Row) (catalog : names rows) (bound : fits rows)
    (c : gate.Connection) (size : Admission.bounded c (request id .describe es))
    (allowed : Operation.accepted c (request id .describe es))
    (a : gate.Answers T) (result : Row → T) (enc : T → V2.Json)
    (all : V2.Payload.result .send .describe (enc a.catalog))
    (member : ∀ r ∈ rows, V2.Payload.result .send .describe (enc (result r))) :
    let p : gate.proto.catalog.DescribeParams := ⟨title⟩
    let call := gate.proto.catalog.Call.Describe p
    ∃ x row out, decode es diagnostic d = ok x ∧
      select rows title small = ok row ∧ (∀ r ∈ row, r ∈ rows ∧ title = some r.name) ∧
      let answer := {a with description := row.map result}
      Operation.dispatch c (request id .describe es) (fun _ => x) (fun _ => answer) =
        ok (.dispatched (some (operand es)) id call out (Operation.attempted id out)) ∧
      (Operation.read id out).id = id.val ∧ (Operation.read id out).subscribed = c.subscribed ∧
      Operation.describeAction p answer (Operation.read id out).action ∧
      Operation.immediateBody .describe enc id.val (Operation.read id out).action ∧
      attempt id enc (Operation.read id out).action := by
  intro p call
  obtain ⟨x,read,_,hq⟩ := classified es fields rep bounded diagnostic d
  have parsed : (Operation.field x .describe).parse = .Ok call := by
    cases h : x.describe with
    | Err => simp [good,h] at hq
    | Ok q =>
      rcases q with ⟨t⟩
      have same : title = t := by simpa [h,good] using hq
      simp [Operation.field,Operation.Field.parse,h,p,call,same]
  obtain ⟨row,found,inRows,known⟩ := hit rows catalog bound title small
  let answer := {a with description := row.map result}
  have valid : Operation.handlerEvidence enc answer call := by
    simp only [Operation.handlerEvidence, Operation.method, call, p, answer]
    cases title with
    | none => exact all
    | some t =>
      intro value h
      simp only [Option.mem_def, Option.map_eq_some_iff] at h
      obtain ⟨r,hr,rfl⟩ := h
      exact member r (inRows _ hr).1
  obtain ⟨out,ran,_,model,body⟩ := Operation.issued c _ size allowed .describe
    ((V2.Method.parse_iff _ _).mpr rfl) (fun _ => x) call parsed (fun _ => answer) enc valid
  have lookup : ∀ t ∈ p.method, answer.description.isSome = (V2.Method.parse t).isSome := by
    intro t h
    exact Option.isSome_map.trans (known t h)
  obtain ⟨other,run,stable,subscribed,action⟩ := Operation.describe c.subscribed id p answer lookup
  obtain ⟨_,run',_,correct⟩ := Operation.branches c.subscribed id call answer
  change gate.invoke none c.subscribed id call answer = ok other at run
  rw [run] at run'
  simp only [Result.ok.injEq] at run'
  rw [← run'] at correct
  have same : Operation.read id out = Operation.read id other := model.trans correct.symm
  exact ⟨x,row,out,read,found,inRows,ran,same ▸ stable,same ▸ subscribed,same ▸ action,body,
    attempts id enc p answer _ (same ▸ action)⟩

end CatalogQuery

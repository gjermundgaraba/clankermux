import Pages
import V2.BudgetJoin

open Aeneas Aeneas.Std Result entry pages
open alloc.collections.vec_deque
namespace Pages

def trace (w : Writer) (xs : List Effect) : Writer :=
  ⟨{w.trace with items := w.trace.items ++ xs}⟩

theorem list {size r after} (h : Ready size r after) (w : Writer) (id : Std.I64) :
    ∃ p, dispatch r w id (.List ⟨after⟩) = ok (.Ok (), trace w [.Page id p]) ∧
      page p = model size r after := by
  obtain ⟨p, call, same⟩ := pageOf h
  refine ⟨p, ?_, same⟩
  simp [dispatch, Registry.reply_page, Guard.lock, core.option.Option.unwrap, call, Writer.reply_page,
    VecDeque.push_back, trace]

theorem subscribe {size r} (h : Ready size r none) {j : journal.Registry}
    (limits : j.config.limits = r.config.limits)
    {xs d s} (journalOK : Journal.Valid j.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (w : journal.Writer) (id : Std.I64) (active : Bool)
    (prior : Journal.Subscribers) (room : prior.val.length < Std.Usize.max) :
    ∃ p o l,
      Registry.page_of r r.state none = ok p ∧ page p = model size r none ∧
      o.val = (Journal.publicationCut r.config.limits xs).oldest ∧ l.val = xs.length ∧
      Journal.serves j s xs w id ⟨none, none⟩ active p prior o l .page := by
  obtain ⟨p, call, same⟩ := pageOf h
  obtain ⟨o, l, ov, lv, reply⟩ := Journal.dispatch journalOK bound w id ⟨none, none⟩ active p prior room
  exact ⟨p, o, l, call, same, by rw [← limits]; exact ov, lv, reply⟩

def lookup (s : State) (id : String) :=
  (s.sessions.val.find? (fun r => r.1 == id)).bind (fun r => terminal r.2)

open State.terminal.closure.Insts

theorem get (r : Registry) (id : String) :
    r.get id = ok (match lookup r.state id with
      | some x => .Ok x
      | none => .Err (.NoSuchSession, "")) ∧
    V2.Pages.inspect (rows r.state) id = (lookup r.state id).map full := by
  simp [Registry.get, Guard.lock, core.option.Option.unwrap, State.terminal, Index.find_row,
    lookup, rows, V2.Pages.inspect, List.find?_map, show ∀ r, (row r).1 = r.1 from fun _ => rfl]
  generalize eq : r.state.sessions.val.find? (fun a => a.1 == id) = found
  rcases found with _ | ⟨key, _ | (_|_)⟩ <;>
    simp [row, terminal, V2.Pages.terminal, core.option.Option.and_then, core.option.Option.ok_or_else,
      CoreOpsFunctionFnOnceTupleShared0EntryOptionGuardSession.call_once,
      core.option.OptionShared0T.cloned, GuardSession.Insts.CoreCloneClone.clone,
      runner.Entry.terminal, entry.core.option.Option.as_ref,
      Registry.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
      core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format, core.hint.must_use] <;>
    exact success.mpr ⟨_, rfl, success.mpr ⟨_, rfl, rfl⟩⟩

theorem lookupValid {s : State} (h : ValidRows s) {id t} (eq : lookup s id = some t) : Valid t := by
  obtain ⟨row, hit, matchRow⟩ := Option.bind_eq_some_iff.mp eq
  exact h t (List.mem_filterMap.mpr ⟨row, List.mem_of_find?_eq_some hit, matchRow⟩)

theorem inspect {r : Registry} (h : ValidRows r.state) (w : Writer) (id : Std.I64) (key : String) :
    let out := dispatch r w id (.Inspect ⟨key⟩)
    match V2.Pages.inspect (rows r.state) key with
    | none => ∃ text, out = ok (.Err (.NoSuchSession, text), w)
    | some s => ∃ item, out = ok (.Ok (), trace w [.Reply id item]) ∧ project item = s := by
  obtain ⟨call, expected⟩ := get r key
  cases eq : lookup r.state key with
  | none => simp [expected, dispatch, call, eq, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some t =>
    obtain ⟨item, view, same⟩ := session t (lookupValid h eq) true
    simp [expected, dispatch, call, eq, core.result.Result.Insts.CoreOpsTry.branch,
      Guard.lock, core.option.Option.unwrap, view,
      Writer.reply, VecDeque.push_back, trace]
    exact same

theorem label {r : Registry} (h : ValidRows r.state) (w : Writer) (id : Std.I64)
    (p : proto.message.LabelParams) (fits : p.label.utf8ByteSize ≤ Std.Usize.max) :
    let call := dispatch r w id (.Label p)
    match V2.Pages.label (rows r.state) r.config.limits.label.val r.stopping p.session p.label with
    | .error err => ∃ code text, call = ok (.Err (code, text), w) ∧ Publication.error code = err.code
    | .ok result => ∃ old updated item,
        lookup r.state p.session = some old ∧ updated = {old with label := p.label} ∧
        full updated = result ∧ project item = result.view false ∧
        call = ok (.Ok (), trace w [.Edit updated true, .Emit (.SessionChanged item), .Reply id item]) := by
  obtain ⟨cap, okCap, capVal⟩ := markerCap r.config.limits.label
  obtain ⟨getCall, model⟩ := get r p.session
  have n : UScalar.inBounds .Usize p.label.utf8ByteSize := by scalar_tac
  have cmp : cap.val < p.label.utf8ByteSize ↔ r.config.limits.label.val < p.label.utf8ByteSize := by omega
  by_cases over : r.config.limits.label.val < p.label.utf8ByteSize
  · simp [V2.Pages.label, dispatch, pages.label, alloc.string.String.len, checkedMk n, okCap, cmp, over,
      core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rfl
  simp only [V2.Pages.label, ite_eq_right over, model]
  cases eq : lookup r.state p.session with
  | none =>
    simp [dispatch, pages.label, alloc.string.String.len, checkedMk n, okCap, cmp, over,
      Registry.edit_metadata, getCall, eq, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rfl
  | some old =>
    cases stop : r.stopping with
    | true =>
      simp [dispatch, pages.label, alloc.string.String.len, checkedMk n, okCap, cmp, over,
        Registry.edit_metadata, getCall, eq, core.result.Result.Insts.CoreOpsTry.branch, Registry.is_stopping, stop,
        internal, core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rfl
    | false =>
      let updated := {old with label := p.label}
      have valid : Valid updated := by
        obtain ⟨a,b,c,d⟩ := lookupValid h eq
        exact ⟨a,b,c,d⟩
      obtain ⟨item, returned, view⟩ := session updated valid false
      simp only [Option.map, Bool.false_eq_true, ite_false]
      refine ⟨old, updated, item, rfl, rfl, rfl, view, ?_⟩
      unfold updated at returned ⊢
      simp [dispatch, pages.label, alloc.string.String.len, checkedMk n, okCap, cmp, over,
        Registry.edit_metadata, getCall, eq, core.result.Result.Insts.CoreOpsTry.branch, Registry.is_stopping, stop,
        pages.label.closure.Insts.CoreOpsFunctionFnOnceTupleSessionPairTupleTupleBoolOptionSessionSession.call_once,
        Session.changes, core.option.Option.map,
        Session.changes.closure.Insts.CoreOpsFunctionFnOnceTupleSessionEvent.call_once,
        Drain.change, Drain.publish, core.option.OptionShared0T.cloned, core.option.Option.expect,
        sessionCopy, Writer.emit, Writer.reply, VecDeque.push_back, trace, returned]

open V2.Pages (encoded Envelope DefaultItem)
open V2.Limits (defaults)

private theorem fits {codec : V2.Pages.Codec} {r : Registry} {after id cut}
    (count : r.config.limits.page.val = defaults.page)
    (limit : r.config.limits.max_frame.val = defaults.maxFrame)
    (env : Envelope (model (encoded codec) r after) id cut)
    (items : ∀ s ∈ V2.Pages.candidates (rows r.state) after, DefaultItem codec s) :
    (V2.Pages.payload codec (model (encoded codec) r after) id cut).utf8ByteSize ≤ r.config.limits.max_frame.val := by
  rw [limit]
  have a : defaults.page ≤ Std.Usize.max := by change 32 ≤ Std.Usize.max; scalar_tac
  have b : defaults.maxFrame ≤ Std.Usize.max := by change 1048576 ≤ Std.Usize.max; scalar_tac
  simp only [model, count, limit, Nat.min_eq_left a, Nat.min_eq_left b] at env ⊢
  exact V2.Pages.defaultPage env items

theorem defaultList {codec : V2.Pages.Codec} {r after} (h : Ready (encoded codec) r after)
    (count : r.config.limits.page.val = defaults.page)
    (limit : r.config.limits.max_frame.val = defaults.maxFrame)
    (w : Writer) (id : Std.I64)
    (env : Envelope (model (encoded codec) r after) id.val none)
    (items : ∀ s ∈ V2.Pages.candidates (rows r.state) after, DefaultItem codec s) :
    ∃ p, dispatch r w id (.List ⟨after⟩) = ok (.Ok (), trace w [.Page id p]) ∧
      (V2.Payload.replyObject id.val (V2.Payload.pageObject codec (page p))).bytes ≤ r.config.limits.max_frame.val := by
  obtain ⟨p, call, eq⟩ := list h w id
  refine ⟨p, call, ?_⟩
  rw [V2.Json.bytes, V2.Pages.listPayload, eq]
  exact fits count limit env items

theorem defaultSubscribe {codec : V2.Pages.Codec} {r} (h : Ready (encoded codec) r none)
    (count : r.config.limits.page.val = defaults.page)
    (limit : r.config.limits.max_frame.val = defaults.maxFrame)
    {j : journal.Registry} (limits : j.config.limits = r.config.limits)
    {xs d s} (journalOK : Journal.Valid j.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (w : journal.Writer) (id : Std.I64) (active : Bool)
    (prior : Journal.Subscribers) (room : prior.val.length < Std.Usize.max)
    (env : Envelope (model (encoded codec) r none) id.val
      (some ((Journal.publicationCut r.config.limits xs).oldest, xs.length)))
    (items : ∀ s ∈ V2.Pages.candidates (rows r.state) none, DefaultItem codec s) :
    ∃ p o l,
      Registry.page_of r r.state none = ok p ∧
      Journal.serves j s xs w id ⟨none, none⟩ active p prior o l .page ∧
      (V2.Payload.replyObject id.val
        (V2.Payload.subscribedObject codec ⟨o.val, l.val⟩ (.inl (page p)))).bytes ≤
          r.config.limits.max_frame.val := by
  obtain ⟨p, o, l, call, same, oldest, latest, served⟩ :=
    subscribe h limits journalOK bound w id active prior room
  refine ⟨p, o, l, call, served, ?_⟩
  rw [V2.Json.bytes, V2.Pages.subscriptionPayload, same, oldest, latest]
  exact fits count limit env items

end Pages

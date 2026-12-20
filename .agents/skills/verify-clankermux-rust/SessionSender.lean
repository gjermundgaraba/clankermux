import PagesDispatch
import V2.SessionShape

open Aeneas Aeneas.Std entry V2.Payload

namespace Pages

theorem widths (s : entry.proto.message.Session) : SessionFits (project s) := by
  constructor
  · simp [project]; scalar_tac
  · simp [project]; scalar_tac
  · simp [project]; scalar_tac
  · simp only [project, Option.mem_map]
    rintro e ⟨x, _, rfl⟩
    cases x <;> simp [StreamProof.exit, ExitFits, V2.Payload.I32]; scalar_tac
  · simp [project]; scalar_tac
  · simp [project]; scalar_tac
  · simp [project, attachment, AttachmentFits, Sizing.cells]
    intros; constructor <;> intros <;> scalar_tac
  · simp [project, Pages.command, CommandFits, V2.Payload.I32]
    intros; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> scalar_tac
  · simp [project, record]
    intros; scalar_tac
  · simp [project]; scalar_tac

theorem sender (s : entry.proto.message.Session) :
    V2.Payload.session.accepts .send (sessionObject (project s)) :=
  sessionShape _ (widths s)

theorem pageWidths (p : entry.proto.message.Page) :
    ∀ s ∈ (page p).sessions, SessionFits s := by
  simp only [page, List.mem_map]
  rintro _ ⟨s, _, rfl⟩
  exact widths s

theorem listSender {size r after} (h : Ready size r after) (w : pages.Writer) (id : Std.I64) :
    ∃ p, pages.dispatch r w id (.List ⟨after⟩) = Result.ok (.Ok (), trace w [.Page id p]) ∧
      page p = model size r after ∧ result .send .list (pageObject sessionObject (page p)) := by
  obtain ⟨p, call, same⟩ := list h w id
  exact ⟨p, call, same, sessionPage _ (pageWidths p)⟩

theorem subscribeSender {size r} (h : Ready size r none) {j : journal.Registry}
    (limits : j.config.limits = r.config.limits)
    {xs d s} (journalOK : Journal.Valid j.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (w : journal.Writer) (id : Std.I64) (active : Bool)
    (prior : Journal.Subscribers) (room : prior.val.length < Std.Usize.max) :
    ∃ p o l, pages.Registry.page_of r r.state none = Result.ok p ∧ page p = model size r none ∧
      o.val = (Journal.publicationCut r.config.limits xs).oldest ∧ l.val = xs.length ∧
      Journal.serves j s xs w id ⟨none, none⟩ active p prior o l .page ∧
      result .send .subscribe (subscribedObject sessionObject ⟨o.val,l.val⟩ (.inl (page p))) := by
  obtain ⟨p, o, l, made, same, ov, lv, ran⟩ := subscribe h limits journalOK bound w id active prior room
  refine ⟨p, o, l, made, same, ov, lv, ran, sessionSubscription _ _ ?_ ?_⟩
  · simp; scalar_tac
  · intro q eq
    cases eq
    exact pageWidths p

theorem inspectSender {r : pages.Registry} (h : ValidRows r.state) (w : pages.Writer)
    (id : Std.I64) (key : String) {s} (found : V2.Pages.inspect (rows r.state) key = some s) :
    ∃ item, pages.dispatch r w id (.Inspect ⟨key⟩) = Result.ok (.Ok (), trace w [.Reply id item]) ∧
      project item = s ∧ result .send .inspect (sessionObject s) := by
  have call := inspect h w id key
  rw [found] at call
  obtain ⟨item, sent, same⟩ := call
  exact ⟨item, sent, same, same ▸ sender item⟩

theorem labelSender {r : pages.Registry} (h : ValidRows r.state) (w : pages.Writer)
    (id : Std.I64) (p : proto.message.LabelParams) (fits : p.label.utf8ByteSize ≤ Std.Usize.max)
    {s} (success : V2.Pages.label (rows r.state) r.config.limits.label.val r.stopping
      p.session p.label = .ok s) :
    ∃ updated item,
      pages.dispatch r w id (.Label p) = Result.ok (.Ok (), trace w
        [.Edit updated true, .Emit (.SessionChanged item), .Reply id item]) ∧
      project item = s.view false ∧ result .send .label (sessionObject (s.view false)) := by
  have call := label h w id p fits
  rw [success] at call
  obtain ⟨_, updated, item, _, _, _, same, sent⟩ := call
  exact ⟨updated, item, sent, same, same ▸ sender item⟩

end Pages

import V2.PayloadFields
import V2.Discovery
import V2.SessionJson

namespace V2.Payload

open Fields

private theorem optional {α : Type} {name ty fs xs} {f : α → Json} {v : Option α}
    (ok : ∀ a ∈ v, Shape.accepts .send ty (f a))
    (present : ∀ a, f a ≠ .null) (rest : Corresponds fs xs) :
    Corresponds (⟨name,.nullAsAbsent,ty⟩ :: fs) (optionalField name f v ++ xs) := by
  unfold optionalField
  cases v with
  | none => exact addField none (by rfl) rest
  | some x => exact one (ok x rfl) (present x) rest

private theorem lastOpt {α : Type} {name ty} {f : α → Json} {v : Option α}
    (ok : ∀ a ∈ v, Shape.accepts .send ty (f a)) (present : ∀ a, f a ≠ .null) :
    Corresponds [⟨name,.nullAsAbsent,ty⟩] (optionalField name f v) := by
  rw [← List.append_nil (optionalField _ _ _)]
  exact optional ok present fieldsDone

def I32 (n : Int) := -(2^31) ≤ n ∧ n < 2^31

private theorem int {n : Int} (h : I32 n) :
    (Shape.sint 32).accepts .send (.int n) := by
  rw [Shape.accepts, decide_eq_true_eq]
  exact h

theorem sizeShape (s : SizeInfo) (fit : ∀ n ∈ s.owner, n < 2^64) :
    sizeInfo.accepts .send (sizeObject s) := by
  simp only [sizeObject, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (by apply variant; cases s.policy <;> decide) (by simp)
  apply lastOpt _ (by simp)
  exact fun n h => uint (fit n h)

def CommandFits (c : Command) : Prop :=
  c.start < 2^64 ∧ (∀ n ∈ c.output, n < 2^64) ∧ (∀ n ∈ c.end, n < 2^64) ∧
    ∀ n ∈ c.exit, I32 n

def ExitFits : Exit → Prop
  | .code n => I32 n
  | .signal _ => True

def AttachmentFits (a : AttachmentInfo) : Prop :=
  a.channel < 2^64 ∧ ∀ d ∈ a.viewport, d.cols < 2^16 ∧ d.rows < 2^16

structure SessionFits (s : Session) : Prop where
  pid : ∀ n ∈ s.pid, n < 2^32
  cols : s.cols < 2^16
  rows : s.rows < 2^16
  exit : ∀ e ∈ s.exit, ExitFits e
  offset : s.cursor.offset < 2^64
  marker : s.cursor.marker < 2^64
  attachments : ∀ a ∈ s.attachments, AttachmentFits a
  command : ∀ c ∈ s.command, CommandFits c
  records : ∀ rs ∈ s.programStatus, ∀ r ∈ rs, ∀ n ∈ r.progress, n < 2^8
  owner : ∀ n ∈ s.size.owner, n < 2^64

private theorem stateChoice (x : ProgramState) :
    programState.accepts .send (.str (programName x)) := by
  apply variant; cases x <;> decide

theorem commandShape (c : Command) (fit : CommandFits c) :
    command.accepts .send (commandObject c) := by
  simp only [commandObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (uint fit.1) (by simp)
  refine optional ?_ (by simp) ?_
  · exact fun n h => uint (fit.2.1 n h)
  refine optional ?_ (by simp) ?_
  · exact fun n h => uint (fit.2.2.1 n h)
  apply lastOpt _ (by simp)
  exact fun n h => int (fit.2.2.2 n h)

theorem attentionShape (a : Attention) : attention.accepts .send (attentionObject a) := by
  simp only [attentionObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (stateChoice _) (by simp)
  apply optional (fun x _ => text x) (by simp)
  apply optional (fun x _ => text x) (by simp)
  apply optional (fun x _ => text x) (by simp)
  exact one (text _) (by simp) fieldsDone

theorem recordShape (r : StatusRecord) (fit : ∀ n ∈ r.progress, n < 2^8) :
    statusRecord.accepts .send (recordObject r) := by
  simp only [recordObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (text _) (by simp)
  apply one (stateChoice _) (by simp)
  apply optional (fun x _ => text x) (by simp)
  apply optional (fun x _ => text x) (by simp)
  apply optional (fun x _ => text x) (by simp)
  apply optional (fun x _ => text x) (by simp)
  refine optional ?_ (by simp) ?_
  · exact fun n h => uint (fit n h)
  apply one (text _) (by simp)
  exact lastOpt (fun x _ => boolean x) (by simp)

theorem exitShape (e : Exit) (fit : ExitFits e) : exit.accepts .send (exitObject e) := by
  cases e with
  | code n =>
    rw [exit, Shape.accepts, Shape.accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    refine ⟨.inr rfl, .inl ?_⟩
    apply object (by decide)
    exact one (int fit) (by simp) fieldsDone
  | signal name =>
    rw [exit, Shape.accepts, Shape.accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    refine ⟨.inr rfl, .inr ?_⟩
    apply object (by decide)
    exact one (text _) (by simp) fieldsDone

theorem attachmentShape (a : AttachmentInfo) (fit : AttachmentFits a) :
    attachmentInfo.accepts .send (attachmentObject a) := by
  simp only [attachmentObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (uint fit.1) (by simp)
  refine one ?_ (by simp [peerObject]) ?_
  · apply obj (by decide)
    exact one (text _) (by simp) (one (text _) (by simp) fieldsDone)
  apply one (boolean _) (by simp)
  refine optional ?_ (by simp [cellsObject]) ?_
  · intro d hd
    apply obj (by decide)
    exact one (uint (fit.2 d hd).1) (by simp) (one (uint (fit.2 d hd).2) (by simp) fieldsDone)
  apply one (text _) (by simp)
  exact lastOpt (fun x _ => text x) (by simp)


theorem sessionShape (s : Session) (h : SessionFits s) : session.accepts .send (sessionObject s) := by
  simp only [sessionObject, List.append_assoc, List.cons_append, List.nil_append]
  apply obj (by decide)
  apply one (text _) (by simp)
  apply one (text _) (by simp)
  apply one (by apply variant; cases s.status <;> decide) (by simp)
  apply one (array (fun x _ => text x)) (by simp)
  apply one (text _) (by simp)
  refine optional (fun n hn => uint (h.pid n hn)) (by simp) ?_
  apply one (uint h.cols) (by simp)
  apply one (uint h.rows) (by simp)
  apply one (text _) (by simp)
  apply one (text _) (by simp)
  apply one (by apply variant; cases s.onExit <;> decide) (by simp)
  apply one (text _) (by simp)
  apply optional (fun x _ => text x) (by simp)
  refine optional (fun e he => exitShape e (h.exit e he)) (by intro e; cases e <;> simp [exitObject]) ?_
  apply one (uint h.offset) (by simp)
  apply one (uint h.marker) (by simp)
  apply one (array (fun a ha => attachmentShape a (h.attachments a ha))) (by simp)
  refine optional (fun c hc => commandShape c (h.command c hc)) (by simp [commandObject]) ?_
  refine optional (fun rs hr => array (fun r hm => recordShape r (h.records rs hr r hm))) (by simp) ?_
  apply optional (fun a _ => attentionShape a) (by simp [attentionObject])
  exact one (sizeShape s.size h.owner) (by simp [sizeObject]) fieldsDone

theorem sessionPage (p : Pages.Page) (h : ∀ s ∈ p.sessions, SessionFits s) :
    result .send .list (pageObject sessionObject p) :=
  (pageShape sessionObject p).mpr (fun s hs => sessionShape _ (h s hs))

theorem sessionSubscription (cut : Journal.Cut) (body : Pages.Page ⊕ Bool)
    (limits : cut.oldest < 2^64 ∧ cut.latest < 2^64)
    (h : ∀ p, body = .inl p → ∀ s ∈ p.sessions, SessionFits s) :
    result .send .subscribe (subscribedObject sessionObject cut body) :=
  (subscribedShape sessionObject cut body).mpr
    ⟨fun p hp => sessionPage p (h p hp), by exact_mod_cast limits.1, by exact_mod_cast limits.2⟩

end V2.Payload

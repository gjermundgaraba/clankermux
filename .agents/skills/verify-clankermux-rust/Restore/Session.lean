import Restore.Views

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore
noncomputable section

def asPolicy : restoring.proto.message.SizePolicy → entry.proto.message.SizePolicy
  | .Fixed => .Fixed
  | .Latest => .Latest
  | .Smallest => .Smallest

def asOnExit : restoring.proto.message.OnExit → entry.proto.message.OnExit
  | .Remove => .Remove
  | .Keep => .Keep

def asExit : restoring.proto.message.Exit → entry.proto.message.Exit
  | .Code n => .Code n
  | .Signal s => .Signal s

def page (t : installed.Session) : Result entry.pages.Session :=
  match t.body, t.attached.val with
  | .Parked b, [] => do
    let c ← current t.commands
    ok {
      id := t.id, label := t.label, argv := t.argv, cwd := t.cwd, on_exit := asOnExit t.on_exit
      created_at := t.created_at, exited_at := t.exited_at, exit := t.exit.map asExit
      text_limit := t.text_limit, attached := .new _, size_policy := asPolicy t.size_policy
      size_owner := t.size_owner, records := ⟨.new _, none⟩, commands := c
      body := .Parked ⟨b.cols, b.rows, b.title, b.pwd, b.offset, b.marker⟩ }
  | _, _ => fail .panic

def read (t : installed.Session) (tick : Std.U64) (inspect : Bool) : Result entry.proto.message.Session :=
  do let p ← page t; Observed.observe p (asTable t.records tick) inspect

def publish (tick : Std.U64) : Publish := fun (t, inspect) => do
  let raw ← read t tick inspect
  ok (fromPage raw)

private def projected (i : Image) : V2.Session where
  id := i.id
  label := i.label
  status := V2.Status.ofObservation false i.terminal.exitedAt
  argv := i.argv
  cwd := i.cwd
  pid := none
  cols := i.body.cols
  rows := i.body.rows
  title := V2.truncate i.body.title i.limits.text
  pwd := V2.truncate i.body.pwd i.limits.text
  onExit := i.terminal.onExit
  createdAt := i.createdAt
  exitedAt := i.terminal.exitedAt
  exit := i.exit
  cursor := i.body.cursor
  attachments := []
  command := V2.Command.current i.commands
  programStatus := some []
  attention := none
  size := i.size

set_option maxHeartbeats 1200000 in
private theorem fromImage (t : installed.Session) (i : Image)
    (agree : image t = some i) (empty : i.transient.attachments = 0)
    (title : i.body.title.utf8ByteSize ≤ Std.U32.max)
    (path : i.body.pwd.utf8ByteSize ≤ Std.U32.max) :
    ∃ p, page t = ok p ∧ Pages.Valid p ∧ Pages.full p = projected i ∧ reported t.records = i.records := by
  unfold image at agree
  cases body : t.body with
  | Live _ => simp [body] at agree
  | Parked b =>
    rw [body] at agree
    cases agree
    have no : t.attached.val = [] := List.length_eq_zero_iff.mp empty
    obtain ⟨cmd, here, chosen⟩ := commandView t.commands
    have policyEq (x : restoring.proto.message.SizePolicy) : Sizing.policy (asPolicy x) = policy x := by
      cases x <;> rfl
    have onExitEq (x : restoring.proto.message.OnExit) : Pages.onExit (asOnExit x) = onExit x := by
      cases x <;> rfl
    have exitEq (x : restoring.proto.message.Exit) : StreamProof.exit (asExit x) = exit x := by
      cases x <;> rfl
    simp only [page, body, no, here, bind_ok]
    refine ⟨_, rfl, ⟨title, path, ?_, ?_⟩, ?_⟩
    · intro l h; contradiction
    · change b.offset.val ≤ Std.U64.max; scalar_tac
    · simp [Pages.full, Pages.coords, Pages.title, Pages.pwd, projected, terminal,
        chosen, policyEq, onExitEq, exitEq, Function.comp_def]

theorem toProto (s : park.Loaded) (cfg : Config) (a : V2.Publication.Announcement)
    (h : WellFormed s) (t : installed.Session) (tick : Std.U64)
    (hi : image t = some { beforeAnnouncement (saved s) (limits cfg.limits)
      (load retained (saved s)) with announced := a })
    (inspect : Bool) :
    ∃ v, read t tick inspect = ok v ∧ Pages.project v = visible (saved s) (limits cfg.limits) inspect := by
  obtain ⟨p, ready, valid, expected, rows⟩ := fromImage t _ hi rfl h.title h.path
  obtain ⟨v, call, view⟩ := summary t.records tick (rows.symm ▸ h.depth) p valid inspect
  refine ⟨v, by simp only [read, ready, bind_ok, call], ?_⟩
  rw [view, expected, rows]
  cases inspect <;> simp [projected, visible, beforeAnnouncement, V2.Status.ofObservation,
    load, V2.Restore.retained]

end
end Restore

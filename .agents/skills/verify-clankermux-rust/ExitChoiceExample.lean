import ExitChoice

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication Publication.Trace ExitBatch ExitSchedule V2.ExitOrder
open V2.Publication (publications Numbered)

namespace ExitChoice.Example

private def row (label : String) (status : proto.message.Status) (stamp : Option String)
    (code : Option proto.message.Exit) (marker : Std.U64) : ExitBatch.Snapshot :=
  ⟨"t", label, status, .new _, "/home", none, 80#u16, 24#u16, "", "", .Keep, "created",
    stamp, code, 2#u64, marker, .new _, none, none, none, ⟨.Latest, none⟩⟩

private def session (label : String) (stamp : Option String) (code : Option sealed.proto.message.Exit)
    (body : sealed.SealedBody) : sealed.Session :=
  ⟨"t", label, .Keep, stamp, code, .new _, .Latest, none, ⟨(), .new _⟩, .new _, ⟨false, none, none⟩, body⟩

private def done (label : String) := row label .Exited (some "later") (some (.Code 7#i32)) 1#u64
private def restored (label : String) := row label .Restored none none 0#u64

private def screens (label : String) := session label (some "later") (some (.Code 7#i32))
  (.Live ⟨⟨2#u64, 1#u64⟩, none, false, ⟨80#u16, 24#u16, none, none⟩⟩)
private def parked (label : String) := session label none none (.Parked ⟨2#u64, 0#u64⟩)

private def at' (i : Nat) := if i < 2 then "" else "new"

private def history (i : Nat) : V2.Session :=
  if i = 0 then Pages.project (row "" .Running none none 0#u64) else Pages.project (done (at' i))

private def state : lifecycle.State := ⟨fun _ => some (.Standalone 9#u64)⟩

private theorem fits : "t".toByteArray.size ≤ Std.U32.max := by
  have : "t".toByteArray.size = 1 := by decide
  scalar_tac

private theorem found : terminal (slots state "t") = some 9#u64 := by
  unfold slots
  rw [dite_eq_left fits]
  rfl

private theorem edited (label next : String) (s : String → sealed.Session) (set : ∀ a b, {s a with label := b} = s b) :
    ExitSeal.Step (s label) (s next) :=
  .label (p := ⟨"t", next⟩) (by simp only [sealed.label]; rw [set])

theorem racingClaim :
    let v : sealed.proto.message.Viewport := ⟨⟨96#u16, 30#u16, none, none⟩, some .Claim, none⟩
    let pending : sealed.Pending := ⟨⟨⟨110#u16, 32#u16, none, none⟩, none, none⟩, 2#u64, true⟩
    let l : sealed.Live := ⟨⟨2#u64, 1#u64⟩, some pending, true, ⟨80#u16, 24#u16, none, none⟩⟩
    let s :=
      { screens "late" with
        body := .Live l
        size_owner := some 2#u64
        attached := .from [⟨1#u64, some ⟨96#u16, 30#u16⟩⟩, ⟨2#u64, some ⟨110#u16, 32#u16⟩⟩] (by scalar_tac)}
    let t := {s with body := .Live {l with pending := none}, viewers.recorded := some (1#u64, v.size)}
    sealed.claim s 1#u64 v = ok (true, t) ∧ ExitSeal.Step s t ∧ ExitSeal.fields t = ExitSeal.fields s := by
  intro v pending l s t
  have run : sealed.claim s 1#u64 v = ok (true, t) := by
    simp [sealed.claim, sealed.Session.record_viewport, sealed.Session.apply_report,
      core.option.Option.take, core.option.Option.is_some_and, core.option.Option.is_some,
      sealed.Session.apply_report.closure.Insts.CoreOpsFunctionFnOnceTuplePendingBool.call_once,
      t, s, screens, session, l, pending]
  have step := ExitSeal.Step.claim run
  exact ⟨run, step, ExitSeal.frame step (by decide)⟩

theorem endings (key lock : Std.U64) (busy : Bool) :
    let quiet : Choice := ⟨slots state, .exited, ⟨1, 1, false⟩, done "", done ""⟩
    let overtaken : Choice := ⟨slots state, .exited, ⟨2, 1, false⟩, done "", done "new"⟩
    let final := Stage.finished (some key) false
    ∃ next : lifecycle.State,
      let after := Action.event (slots next) (.SessionRemoved "t")
      let first := [.summary quiet, after]
      let second := [.page ⟨2, 2, true⟩ (done "new"), .summary overtaken, after]
      lifecycle.retire state (toStr "t" fits) = ok (some 9#u64, next) ∧
      Selected "t" history 1 first ∧ Selected "t" history 1 second ∧
      Retained history 1 (fun i => screens (at' i)) first ∧ Retained history 1 (fun i => screens (at' i)) second ∧
      Schedule "t" true (some (done "")) final [some key, some key] .removed (raw first) ∧
      Schedule "t" true (some (done "")) final [some key, some key] .removed (raw second) ∧
      publications 0 ((sent first).map observe) =
        [⟨1, .sessionExited (Pages.project (done ""))⟩, ⟨2, .sessionRemoved "t"⟩] ∧
      publications 0 ((sent second).map observe) =
        [⟨1, .sessionExited (Pages.project (done "new"))⟩, ⟨2, .sessionRemoved "t"⟩] := by
  intro quiet overtaken final
  obtain ⟨_, _, next, retire, schedule, _⟩ := contenders (done "") rfl rfl fits key lock (9#u64) state
    found busy
  refine ⟨next, retire, ?_, ?_, ?_, ?_, schedule, schedule, rfl, rfl⟩
  · refine ⟨rfl, ⟨by decide, by decide, by simp [quiet], trivial⟩, ?_, ?_, ?_, ?_⟩
    · intro c member
      simp at member
      subst c
      rfl
    · intro c member _
      simp at member
      subst c
      rfl
    · intro m e member
      simp at member
      obtain ⟨_, rfl⟩ := member
      simp [Other]
    · intro i
      unfold history
      split <;> rfl
  · refine ⟨rfl, ⟨by decide, by decide, by simp, by decide, by decide, by simp [overtaken], trivial⟩, ?_, ?_, ?_, ?_⟩
    · intro c member
      simp at member
      subst c
      rfl
    · intro c member _
      simp at member
      subst c
      rfl
    · intro m e member
      simp at member
      obtain ⟨_, rfl⟩ := member
      simp [Other]
    · intro i
      unfold history
      split <;> rfl
  · constructor
    · rintro i lower ⟨c, member, upper⟩
      simp [requests, Action.request, quiet] at member
      subst c
      exact (Nat.not_lt.mpr lower upper).elim
    · intro i lower _
      simp only [history, show i ≠ 0 by omega, ite_false]
      rfl
  · constructor
    · intro i _ _
      exact edited _ _ screens (fun _ _ => rfl)
    · intro i lower _
      simp only [history, show i ≠ 0 by omega, ite_false]
      rfl

theorem loaded (lock : Std.U64) (busy : Bool) :
    let change : Choice := ⟨slots state, .changed, ⟨1, 1, false⟩, restored "new", restored "new"⟩
    ∃ next : lifecycle.State,
      let xs := [.page ⟨0, 0, true⟩ (restored ""), .summary change, .event (slots next) (.SessionRemoved "t")]
      let rows := fun i => if i = 0 then "" else "new"
      let history := fun i => Pages.project (restored (rows i))
      Selected "t" history 0 xs ∧ Retained history 0 (fun i => parked (rows i)) xs ∧
      Schedule "t" false none .loaded [none] .removed (raw xs) ∧
      publications 0 ((sent xs).map observe) =
        [⟨1, .sessionChanged (Pages.project (restored "new"))⟩, ⟨2, .sessionRemoved "t"⟩] := by
  intro change
  obtain ⟨next, retire, hidden⟩ := retirement state "t" fits
  let s : closing.Locked := ⟨⟨.Parked (), none, false, .new _⟩, none⟩
  have call : closing.remove s s.session (toStr "t" fits) =
      ok (.Ok (.Now "t" none, alloc.vec.Vec.new AttachmentEnd.Attempt), s) := by
    simp [closing.remove, closing.Session.status, s, AttachmentEnd.allFinished, AttachmentEnd.viewers,
      V2.AttachmentEnd.explicit, closing.proto.message.Status.Insts.CoreCmpPartialEqStatus.eq,
      closing.proto.message.Status.read_discriminant, closing.alloc.string.ToString.Blanket.to_string,
      closing.core.option.Option.Insts.CoreCloneClone.clone, decodeStr_toStr]
  have start : Schedule "t" false none .loaded [] .listed [] := .loaded rfl
  have edit := start.offer (e := .SessionChanged (restored "new")) (m := slots state) trivial
    (by simp [visible, found])
  have admitted := edit.request (key := none) (decodeStr_toStr _ _) call (by simp [Stage.phase]) rfl
    (.inl (by rw [decodeStr_toStr]))
  have work := withdraw empty "t" none (terminal (slots state "t")) lock busy
  have taken := admitted.take (gate := none) (by simp) found work trivial
  refine ⟨next, ⟨rfl, ⟨by decide, by decide, by simp, by decide, by decide, by simp [change], trivial⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, taken.removed (slots next), ?_⟩
  · intro c member
    simp at member
    subst c
    rfl
  · intro c member kind
    simp at member
    subst c
    cases kind
  · intro m e member
    simp at member
    obtain ⟨_, rfl⟩ := member
    simp [Other]
  · intro _; rfl
  · intro _ _ _
    exact edited _ _ parked (fun _ _ => rfl)
  · intro _ _ _; rfl
  · have seen : visible (slots state) "t" = true := by simp [visible, found]
    have key : (Pages.project (restored "new")).id = "t" := rfl
    simp [sent, List.filterMap_cons, Action.sent, Kind.event, change, observe, project, publications,
      V2.Publication.offer, V2.Publication.allow, key, seen]

end ExitChoice.Example

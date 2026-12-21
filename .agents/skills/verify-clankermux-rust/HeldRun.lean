import DrainHeld

open Aeneas Aeneas.Std Result client_step
open V2.Client (Attempt Replay play stopped)
namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)

@[local simp] private theorem ordinary (T : Type) : @Loan.mutable T client_step.ordinary = false := rfl

attribute [local simp] client_step.core.result.Result.Insts.CoreOpsTry.branch borrow
  Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

inductive Attempts (p : Decode) :
    Attachment H → Log H → List Frame → List Attempt → Prop
  | empty {s seen} : Attempts p s seen [] []
  | pass {s seen f next called fs qs}
      (ok : s.dispatch_held h d f seen p = ok (.Ok (),next,called))
      (tail : Attempts p next called fs qs) :
      Attempts p s seen (f::fs) (item s f p :: qs)
  | stop {s seen f e next called fs}
      (fail : s.dispatch_held h d f seen p = ok (.Err e,next,called)) :
      Attempts p s seen (f::fs) (item s f p :: fs.map fun rest => ⟨event rest p,true⟩)

theorem bodies {p : Decode} {s : Attachment H} {seen : Log H} {fs : List Frame} {qs : List Attempt}
    (run : Attempts h d p s seen fs qs) :
    qs.map Attempt.body = fs.map (event · p) := by
  induction run <;> simp_all [item,List.map_map,Function.comp_def]

theorem sequence (start s : Attachment H) (base seen : Log H) (m : Replay) (p : Decode)
    (it : alloc.vec.into_iter.IntoIter Frame) (fs : List Frame) (list : it.val = fs)
    (current : Reflects start s base seen m) (open_ : m.failure = none)
    (tags : ∀ f ∈ fs, tagged f ∧ room f p) (fit : m.cursor.marker + fs.length ≤ Std.U64.max) :
    ∃ qs r next calls, Attempts h d p s seen fs qs ∧
      Attachment.dispatch_held_loop h d it s seen p = ok (r,next,calls) ∧
      Reflects start next base calls (play m qs) ∧ same r (play m qs) := by
  induction fs generalizing it s seen m with
  | nil =>
    refine ⟨[],.Ok (),s,seen,.empty,?_,current,?_⟩
    · simp only [Attachment.dispatch_held_loop.eq_def h d it,alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
    · simp [same,play,open_]
  | cons f fs ih =>
    have taken : ∃ rest : alloc.vec.into_iter.IntoIter Frame,
        alloc.vec.into_iter.IteratorIntoIter.next it = ok (some f,rest) ∧ rest.val = fs := by
      simp [alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
      exact ⟨_,rfl,by simp⟩
    obtain ⟨rest,step,data⟩ := taken
    obtain ⟨tag,space⟩ := tags f (by simp)
    simp only [List.length_cons] at fit
    obtain ⟨r,mid,heard,applied,updated,answer⟩ :=
      one h d start s base seen m f p current open_ tag space (by omega)
    simp only [Attachment.dispatch_held_loop.eq_def h d it,step,bind_ok]
    cases r with
    | Ok _ =>
      have remaining : (m.next (item s f p)).cursor.marker + fs.length ≤ Std.U64.max := by
        have := V2.Client.spent m (item s f p)
        omega
      obtain ⟨qs,r,next,calls,trace,run,when,reply⟩ :=
        ih mid heard _ rest data updated (answer.1.mp rfl) (fun g mem => tags g (by simp [mem])) remaining
      exact ⟨_,r,next,calls,.pass applied trace,by simp [applied,run],when,reply⟩
    | Err e =>
      have failed : (m.next (item s f p)).failure.isSome := by
        simp [same] at answer
        cases q : (m.next (item s f p)).failure <;> simp_all
      refine ⟨_,.Err e,mid,heard,.stop applied,by simp [applied],?_⟩
      change Reflects _ _ _ _ (play (m.next (item s f p)) _) ∧ same _ (play (m.next (item s f p)) _)
      rw [stopped _ _ failed]
      exact ⟨updated,answer⟩

def exited (s : Attachment H) : Bool :=
  match s.session.map client.proto.message.Session.status with
  | some .Exited => true
  | _ => false

def transferred (s : Attachment H) (t : Terminal H) : Attachment H :=
  {s with state := if exited s then .Ended (some t) else .Streaming t}

theorem transfer (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (t : Terminal H) (owned : decoder.into = .Ok t) (visible : decoder.terminal.isSome)
    (drain : decoder.drain = .Ok ()) (finished : decoder.finished) :
    s.snapshot_end h d = ok (.Ok held,transferred s t) := by
  have ready : decoder.terminal ≠ none := by intro idle; simp [idle] at visible
  simp [Attachment.snapshot_end, boot, core.mem.replace,
    Decoder.impl.terminal, core.option.Option.as_mut, core.option.Option.is_none,
    Decoder.drain_pages, Decoder.impl.finished, Decoder.owned, Decoder.into_terminal,
    core.result.Result.map_err,ready,drain,finished,owned]
  unfold transferred exited
  cases q : s.session with
  | none => simp [core.option.Option.as_ref,core.option.Option.map]
  | some x =>
    cases sx : x.status <;>
      simp [core.option.Option.as_ref,core.option.Option.map,sx,client_step.status,
        Attachment.snapshot_end.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0SessionStatus.call_once]

def start (s : Attachment H) (t : Terminal H) : Replay :=
  ⟨position s,exited s,t.calls.map work,[],none⟩

theorem replay (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (t : Terminal H) (owned : decoder.into = .Ok t) (visible : decoder.terminal.isSome)
    (drain : decoder.drain = .Ok ()) (finished : decoder.finished)
    (last : Frame) (tag : last.header.frame_type = .SnapshotEnd)
    (seen : Log H) (p : Decode)
    (tags : ∀ f ∈ held.val, tagged f ∧ room f p)
    (fit : s.cursor.marker.val + held.val.length ≤ Std.U64.max) :
    ∃ qs r next calls, Attempts h d p (transferred s t) seen held.val qs ∧
      s.dispatch_held h d last seen p = ok (r,next,calls) ∧
      Reflects s next seen calls (play (start s t) qs) ∧ same r (play (start s t) qs) := by
  have commit := transfer h d s decoder held charge boot t owned visible drain finished
  have match_ : Reflects s (transferred s t) seen seen (start s t) := by
    refine ⟨rfl,?_,?_,rfl,rfl,.start⟩
    · cases state : exited s <;> simp [phase,start,transferred,state]
    · cases state : exited s <;> simp [operations,start,transferred,state,ClientReply.visible]
  obtain ⟨qs,r,next,calls,trace,run,outcome,result⟩ :=
    sequence h d s _ seen seen _ p held held.val rfl match_ rfl tags fit
  refine ⟨qs,r,next,calls,trace,?_,outcome,result⟩
  rw [Attachment.dispatch_held]
  simp [tag,commit,alloc.vec.IntoIteratorVec.into_iter]
  exact (bind_ok (α := alloc.vec.into_iter.IntoIter Frame) held
    (fun it => Attachment.dispatch_held_loop h d it (transferred s t) seen p)).trans run

theorem aligned (s before final : Attachment H) (base seen calls : Log H) (t : Terminal H)
    (p : Decode) (fs : List Frame) (qs : List Attempt) (limit : Nat) (cursor : V2.Cursor)
    (traced : Attempts h d p before seen fs qs)
    (outcome : Reflects s final base calls (play (start s t) qs))
    (success : same (.Ok ()) (play (start s t) qs))
    (matches_ : V2.track limit (position s) (fs.filterMap (event · p)) = some cursor) :
    position final = cursor ∧ Sent base s.session (fs.filterMap (event · p)) calls := by
  have body : qs.filterMap (·.body) = fs.filterMap (event · p) := by
    have eq := congrArg (List.filterMap id) (bodies h d traced)
    simpa [List.filterMap_map,Function.comp_def] using eq
  rw [← body] at matches_ ⊢
  obtain ⟨last,history⟩ := V2.Client.tracks (start s t) qs limit cursor (success.1.mp rfl) matches_
  refine ⟨outcome.now.trans last,?_⟩
  have all := outcome.events
  rw [history] at all
  exact all

theorem accepted (s final : Attachment H) (base calls : Log H) (t : Terminal H)
    (qs : List Attempt) (r : Reply) (limit : Nat) (cursor : V2.Cursor)
    (events : List V2.StreamEvent) (outcome : Reflects s final base calls (play (start s t) qs))
    (result : same r (play (start s t) qs))
    (ready : V2.Client.Playable (exited s) qs events)
    (aligned : V2.track limit (position s) events = some cursor) :
    r = .Ok () ∧ position final = cursor ∧ Sent base s.session events calls := by
  obtain ⟨go,last,ran⟩ := V2.Client.progress (start s t) qs events limit cursor ready rfl aligned
  refine ⟨result.1.mpr go,outcome.now.trans last,?_⟩
  have history := outcome.events
  rw [ran] at history
  exact history

end NativeReceive

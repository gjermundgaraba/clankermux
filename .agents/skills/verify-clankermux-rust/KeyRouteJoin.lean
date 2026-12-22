import KeyRouteProof
import KeyDrainProof
import ActivityJoin

open Aeneas Aeneas.Std Result key_route
open V2.Client.KeyRoute V2.Client.KeyPrefix V2.Client.CliLink
open CliLinkProof (record)

namespace KeyRouteProof

def Offered (past : List ActivityProof.Chunk) (s : Shell) (client : cli_link.Shell) (link : cli_link.Link)
    (mode : Bool) (bytes : Bytes) :=
  let result := route s.opts.detach_key.bv mode ⟨s.armed.map contents,[]⟩ (contents bytes)
  ∃ (stop : Bool) (out : Bytes) (final : Shell),
    s.route bytes mode = ok (if stop then .Detach out else .Send out,final) ∧
    final.opts = s.opts ∧
    (if stop then result = .detach (contents out) ∧ final.armed = none
     else result = .proceed ⟨final.armed.map contents,contents out⟩) ∧
    ActivityProof.Choice past client link out stop

theorem offer (past : List ActivityProof.Chunk) (s : Shell) (client : cli_link.Shell) (link : cli_link.Link)
    (mode : Bool) (bytes : Bytes) (room : held s.armed + bytes.val.length ≤ Std.Usize.max) :
    Offered past s client link mode bytes := by
  obtain ⟨action,final,call,same,result⟩ := process s bytes mode room
  cases action with
  | Detach b => exact ⟨true,b,final,call,same,result,ActivityProof.keyboardChoice past client link b true⟩
  | Send b => exact ⟨false,b,final,call,same,result,ActivityProof.keyboardChoice past client link b false⟩

private theorem drainedSize {s : key_scan.Shell} {mode flush : Bool} {bytes : Bytes}
    {rest : V2.WireBytes} (parts : splitInput flush mode (contents s.pending) = (contents bytes,rest)) :
    bytes.val.length ≤ s.pending.val.length := by
  have h := congrArg (fun p => p.1.length) parts
  cases flush <;> simp [contents,splitInput,V2.Client.KeyPrefix.splitAt] at h <;> omega

theorem noTerminal (past : List ActivityProof.Chunk) (s : Shell) (queue : key_scan.Shell) (client : cli_link.Shell)
    (link : cli_link.Link) (flush : Bool) (now : Nat)
    (room : held s.armed + queue.pending.val.length ≤ Std.Usize.max) :
    ∃ bytes next, queue.split flush false now = ok (bytes,next) ∧
      splitInput flush false (contents queue.pending) = (contents bytes,contents next.pending) ∧
      next.keys_at = deadline queue.keys_at now (contents next.pending) ∧
      Offered past s client link false bytes := by
  obtain ⟨bytes,next,drain,parts,timer⟩ := KeyDrainProof.drainInput queue flush false now
  have small := drainedSize (s := queue) (bytes := bytes) parts
  exact ⟨bytes,next,drain,parts,timer,offer past s client link false bytes (by omega)⟩

open outer KeyShapeProof KeyScanProof V2.Client.Outer V2.Client.KeyScan V2.Client.KeyShape

theorem receive (past : List ActivityProof.Chunk) (s : key_route.Shell) (queue : key_scan.Shell) (viewer : Expect)
    (client : cli_link.Shell) (link : cli_link.Link) (flush : Bool)
    (before now after : Nat) (room : viewer.expected.items.length ≤ Std.Usize.max)
    (space : held s.armed + queue.pending.val.length ≤ Std.Usize.max) :
    let current := live before (OuterProof.pending viewer)
    let waiting := live after current
    ∃ step bytes next units sent final,
      Expect.expects_string viewer before = ok (strings current,step) ∧
      queue.split flush (strings current) now = ok (bytes,next) ∧
      splitInput flush (strings current) (contents queue.pending) =
        (contents bytes,contents next.pending) ∧
      next.keys_at = deadline queue.keys_at now (contents next.pending) ∧
      Units recognize (strings waiting) (contents bytes) units ∧
      Expect.filter step bytes.deref (sensor classifyBytes (fun _ => after)) after = ok (sent,final) ∧
      (OuterProof.pending final,contents sent) = filter waiting [] units ∧
      Offered past s client link (strings current) sent := by
  intro current waiting
  obtain ⟨step,bytes,next,units,sent,final,seen,drain,parts,timer,parsed,call,result⟩ :=
    KeyDrainProof.receive queue viewer flush before now after room
  have small := drainedSize (s := queue) (bytes := bytes) parts
  have bound := filteredSize waiting [] units
  change (_,_) = filter waiting [] units at result
  rw [← result,conserve parsed] at bound
  simp only [List.length_map,List.length_nil,Nat.zero_add] at bound
  exact ⟨step,bytes,next,units,sent,final,seen,drain,parts,timer,parsed,call,result,
    offer past s client link (strings current) sent (by omega)⟩

private theorem cursorRoute (byte : BitVec 8) (mode : Bool) :
    route byte mode ⟨none,[]⟩ (cursorReport.val.map U8.bv) =
      .proceed ⟨none,cursorReport.val.map U8.bv⟩ := by
  have cut : width mode (cursorReport.val.map U8.bv) = 6 := by cases mode <;> rfl
  have full : (cursorReport.val.map U8.bv).length = 6 := rfl
  have plain : shortcut byte (cursorReport.val.map U8.bv) = false := by
    have noKey : V2.Client.KeyEvent.key (cursorReport.val.map U8.bv) = none := rfl
    rw [shortcut,noKey]; simp [cursorReport]
  rw [route]
  simp only [dite_eq_right (show cursorReport.val.map U8.bv ≠ [] by simp [cursorReport]),
    cut,← full,List.take_length,List.drop_length,step,plain,Bool.false_eq_true,ite_false]
  rw [route]
  rfl

theorem lateCursor (now age : Nat) (delayed : 2000000000 ≤ age)
    (key : Std.U8) (client : cli_link.Shell) (c : cli_link.Connection) (r : cli_link.Receiver)
    (allowed : client.opts.read_only = false) :
    let connected := ActivityProof.replay [] client
    let src := sensor classifyBytes (fun _ => now)
    let shell : key_route.Shell := ⟨⟨key⟩,none⟩
    let link := cli_link.Link.Up c r
    ∃ armed filtered final out,
      Expect.write_pty ⟨true,⟨[],0⟩⟩ cursorReport src = ok armed ∧
      Expect.filter armed cursorReport src (now + age) = ok (filtered,final) ∧
      shell.route filtered false = ok (.Send out,shell) ∧
      out.val = cursorReport.val ∧
      cli_link.keyboard connected link (.Send out) = ok (false,CliLinkProof.observed connected link out,
        record link [(.Input .Input 1#u32 out,cli_link.succeeded c.send_result)]) := by
  intro connected src shell link
  obtain ⟨armed,write,_,respond⟩ := KeyShapeProof.cursor now
  obtain ⟨filtered,final,received,_,sent⟩ := respond age
  rw [ite_eq_right (not_lt.mpr delayed)] at sent
  obtain ⟨stop,out,next,run,opts,result,call⟩ := offer [] shell client link false filtered (by simp [shell,held])
  have routed : route shell.opts.detach_key.bv false ⟨shell.armed.map contents,[]⟩ (contents filtered) =
      .proceed ⟨none,cursorReport.val.map U8.bv⟩ := by
    unfold contents; rw [sent]; exact cursorRoute key.bv false
  rw [routed] at result
  cases stop with
  | true => simp at result
  | false =>
    simp only [Bool.false_eq_true,ite_false,Decision.proceed.injEq,V2.Client.KeyRoute.State.mk.injEq] at result
    have same : next = shell := by
      have clear : next.armed = none := by simpa using result.1.symm
      cases next; simp_all [shell]
    have exactBytes : out.val = cursorReport.val :=
      List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)) result.2.symm
    obtain ⟨_,_,_,_,_,attempt⟩ := call
    have noClaim : ActivityProof.observe [] out.val = false := by rw [exactBytes]; rfl
    have input : cli_link.keyboard connected link (.Send out) = ok (false,CliLinkProof.observed connected link out,
        record link [(.Input .Input 1#u32 out,cli_link.succeeded c.send_result)]) := by
      have nonempty : out.val.length ≠ 0 := by rw [exactBytes]; decide
      simpa [link,connected,CliLinkProof.observed,ActivityProof.replay,CliLinkProof.up,
        batch,send,writable,allowed,nonempty,noClaim,CliLinkProof.trace,alloc.vec.Vec.deref] using attempt
    subst next
    exact ⟨armed,filtered,final,out,write,received,run,exactBytes,input⟩

end KeyRouteProof

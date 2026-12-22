import HeldBridge
import Screen
import Reopen

open Aeneas Aeneas.Std Result client_step
open V2.Client (Attempt Replay play)
namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)

theorem immediate (s after : Attachment H) (dec : Decoder H)
    (boot : s.state = .Bootstrapping dec (.new _) 0#usize)
    (f : Frame) (tag : f.header.frame_type = .Output) (seen calls : Log H) (p : Decode)
    (r : Reply) (stream : s.stream h d f seen p = ok (r,after,calls)) :
    s.dispatch_held h d f seen p = ok (r,after,calls) := by
  rw [Attachment.dispatch_held]
  simp [tag,boot,alloc.vec.Vec.is_empty,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    stream,client_step.core.result.Result.Insts.CoreOpsTry.branch,borrow,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem interleaved (s : Attachment H) (dec : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping dec held charge)
    (chunk last : Frame) (snapshot : chunk.header.frame_type = .Snapshot)
    (tag : last.header.frame_type = .SnapshotEnd) (seen : Log H) (p : Decode)
    (reader : Reader H) (before : Terminal H) (shown : dec.terminal = some before)
    (out : Returned H) (observed : reader.append before (Screen.pushed reader chunk).data = out)
    (success : out.result = .Ok ()) (t : Terminal H) (owned : out.into = .Ok t)
    (visible : out.terminal.isSome) (drain : out.drain = .Ok ()) (finished : out.finished)
    (tags : ∀ f ∈ held.val, tagged f ∧ room f p)
    (fit : s.cursor.marker.val + held.val.length ≤ Std.U64.max) :
    let complete := {s with state := .Bootstrapping out.after held charge}
    s.history h d chunk seen reader =
      ok (.Ok (),complete,seen,(Screen.pushed reader chunk).called .drain) ∧
    ∃ qs r next calls, Attempts h d p (transferred complete t) seen held.val qs ∧
      complete.dispatch_held h d last seen p = ok (r,next,calls) ∧
      Reflects complete next seen calls (play (start complete t) qs) ∧
      same r (play (start complete t) qs) := by
  intro complete
  constructor
  · have read := (Screen.history h d s chunk seen reader dec held charge boot snapshot before shown).2
    simpa only [observed,Screen.answer,success] using read
  · exact replay h d complete out.after held charge rfl t owned visible drain finished last tag seen p tags fit

namespace Example

private def session : client.proto.message.Session :=
  ⟨"s", "", .Running, .new _, "", none, 10#u16, 3#u16, "", "", .Keep, "", none,
    none, 100#u64, 2#u64, .new _, none, none, none, ⟨.Latest, none⟩⟩

private def term (resize : Bool) : Terminal Unit :=
  ⟨(),[],fun _ _ => (),fun _ _ _ _ _ => (resize,())⟩

private def wrote (resize : Bool) := {term resize with calls := [.write [120#u8]]}

private def boot (resize : Bool) : Attachment Unit :=
  ⟨"one",8388608#usize,.Bootstrapping ⟨some (term resize),.Ok (),false,.Ok (term resize)⟩ (.new _) 0#usize,
    ⟨"one",100#u64,2#u64⟩,some session⟩

private def decoder (resize : Bool) : client.Decoder (Terminal Unit) :=
  ⟨some (wrote resize),.Ok (),false,.Ok (term resize)⟩

private def waiting (resize : Bool) : client.Attachment (Terminal Unit) :=
  ⟨"one",8388608#usize,.Bootstrapping (decoder resize) (.new _) 0#usize,⟨"one",101#u64,2#u64⟩,some session⟩

private def origin (resize : Bool) := copy (waiting resize) (decoder resize) (.new _) 0#usize

private def written (resize : Bool) : Log Unit :=
  [(.Output (.from [120#u8] (by scalar_tac)),some (wrote resize),some session)]

private def finish (t : Terminal Unit) : Returned Unit := ⟨some t,true,.Ok t,.Ok (),.Ok ()⟩

private def reader (resize : Bool) : Reader Unit :=
  ⟨[],[],fun _ => finish (term resize),fun t _ => finish t⟩

private def chunk : Frame :=
  ⟨⟨.Snapshot,1#u32,26#u32⟩,.from
    [4#u8,0#u8,6#u8,0#u8,0#u8,0#u8,161#u8,17#u8,138#u8,94#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
     6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,62#u8,235#u8,83#u8,62#u8] (by scalar_tac)⟩

private def last : Frame := ⟨⟨.SnapshotEnd,1#u32,0#u32⟩,.new _⟩

private def decode : Decode where
  resized _ := .ok (3#u64,101#u64,20#u16,5#u16)
  exited _ := .error ""
  gap _ := .error ""
  closed _ := .error ""
  error _ := .error ""

private def resize : client.Frame :=
  ⟨⟨.Resized,1#u32,41#u32⟩,⟨toStr "{\"seq\":3,\"offset\":101,\"cols\":20,\"rows\":5}"⟩⟩

private def put (offset byte : Std.U8) : client.Frame :=
  ⟨⟨.Output,1#u32,9#u32⟩,.from
    [offset,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,byte] (by scalar_tac)⟩

theorem early (shell : Shell) (outcome : Option Outcome) :
    let s := boot true
    let bad := put 101#u8 120#u8
    let tiny : client.Frame := ⟨⟨.Output,1#u32,1#u32⟩,.from [120#u8] (by scalar_tac)⟩
    let mismatch : Reply := .Err (.Desync "")
    let invalid : Reply := .Err (.Protocol "short OUTPUT")
    s.dispatch_held ⟨⟩ ⟨ok ()⟩ (frame bad) [] decode = ok (mismatch,s,[]) ∧
    following shell mismatch outcome = ok (.Fresh,{shell with reopen := false}) ∧
    s.dispatch_held ⟨⟩ ⟨ok ()⟩ (frame tiny) [] decode = ok (invalid,s,[]) ∧
    following shell invalid outcome = ok (.Failed (.Protocol "short OUTPUT"),shell) := by
  intro s bad tiny mismatch invalid
  refine ⟨?_,by simp [following,mismatch],?_,by simp [following,invalid]⟩
  · apply immediate _ _ _ _ _ rfl _ rfl _ _ _ _
    exact offset _ _ s (frame bad) decode [] rfl 101#u64 (.from [120#u8] (by scalar_tac))
      (by rw [parseOutput]; rfl) (by decide +kernel)
  · apply immediate _ _ _ _ _ rfl _ rfl _ _ _ _
    exact short _ _ s (frame tiny) decode [] rfl rfl

private def frames (bad : Bool) :=
  resize :: put 101#u8 121#u8 :: if bad then [put 103#u8 122#u8,put 102#u8 123#u8] else []

private theorem first (allow : Bool) :
    (boot allow).dispatch_held ⟨⟩ ⟨ok ()⟩ (frame (put 100#u8 120#u8)) [] decode =
      ok (.Ok (),origin allow,written allow) := by
  apply immediate _ _ _ _ _ rfl _ rfl _ _ _ _
  exact output _ _ (boot allow) (frame (put 100#u8 120#u8)) decode [] rfl (.from [120#u8] (by scalar_tac))
    (by rw [parseOutput]; rfl) (term allow) rfl 101#u64 rfl

private def Execution (allow bad : Bool) (r : Reply) (next : Attachment Unit) (calls : Log Unit) : Prop :=
  let a := waiting allow
  (boot allow).dispatch_held ⟨⟩ ⟨ok ()⟩ (frame (put 100#u8 120#u8)) [] decode =
      ok (.Ok (),origin allow,written allow) ∧
  ∃ held cost,
    let queued := {a with state := .Bootstrapping (decoder allow) held cost}
    let current := copy queued (decoder allow) held cost
    let complete := {current with state := .Bootstrapping (finish (wrote allow)).after (packed held) cost}
    Bootstrap.Defers ⟨⟩ ⟨ok (wrote allow)⟩ ⟨.new _,none⟩ a (frames bad) queued ∧
    held.val = frames bad ∧
    current.history ⟨⟩ ⟨ok ()⟩ chunk (written allow) (reader allow) =
      ok (.Ok (),complete,written allow, (Screen.pushed (reader allow) chunk).called .drain) ∧
    complete.dispatch_held ⟨⟩ ⟨ok ()⟩ last (written allow) decode = ok (r,next,calls)

private theorem outputs {s : Attachment Unit} {seen : Log Unit} {fs : List Frame} {qs : List Attempt}
    (trace : Attempts ⟨⟩ ⟨ok ()⟩ decode s seen fs qs)
    (all : ∀ f ∈ fs, f.header.frame_type = .Output) :
    qs = fs.map fun f => ⟨event f decode,true⟩ := by
  have one (a : Attachment Unit) (f : Frame) (tag : f.header.frame_type = .Output) :
      item a f decode = ⟨event f decode,true⟩ := by
    cases mode : a.state <;> simp [item,mode,reply,tag]
  induction trace with
  | empty => rfl
  | stop => rw [one _ _ (all _ (by simp))]; rfl
  | pass _ _ ih =>
    rw [one _ _ (all _ (by simp)),ih (fun f mem => all f (by simp [mem]))]
    rfl

private def resized := V2.StreamEvent.marker ⟨3,101,.resized 20 5⟩
private def sent := V2.StreamEvent.output 101 [121]

private def steps (allow bad : Bool) : List Attempt :=
  ⟨some resized,allow⟩ :: ⟨some sent,true⟩ :: if bad then
    [⟨some (.output 103 [122]),true⟩,⟨some (.output 102 [123]),true⟩] else []

private def result (allow bad : Bool) : Replay :=
  play (start (origin allow) (wrote allow)) (steps allow bad)

private theorem run (allow bad : Bool) :
    ∃ r next calls,
      Execution allow bad r next calls ∧ same r (result allow bad) ∧
      Reflects (origin allow) next (written allow) calls (result allow bad) := by
  let a := waiting allow
  have tags : ∀ f ∈ frames bad, Bootstrap.tagged f := by
    have marker : Bootstrap.tagged resize := ⟨.resized,rfl⟩
    have out (x y : Std.U8) : Bootstrap.tagged (put x y) := ⟨.output,rfl⟩
    cases bad <;> simp [frames,marker,out]
  have budget : V2.Client.charge 40 ((frames bad).map Bootstrap.len) ≤ V2.Client.heldLimit := by
    cases bad <;> simp [V2.Client.charge,V2.Client.heldLimit,frames,Bootstrap.len,resize,put,toStr,
      alloc.vec.Vec.val,ByteArray.length_toList] <;> decide +kernel
  obtain ⟨pre,held,cost,defer,_,_,stored,_,equal⟩ :=
    Bootstrap.accumulate ⟨⟩ ⟨ok (wrote allow)⟩ Bootstrap.limits.2.2 (by scalar_tac)
      a (decoder allow) (.new _) 0#usize rfl (by simp [V2.Client.charge,Bootstrap.lengths])
      (frames bad) tags (by simp [frames,Bootstrap.QueueStart,resize]) (by simpa using budget) ⟨.new _,none⟩
  subst pre
  have values : held.val = frames bad := by simpa using stored
  let current := copy {a with state := .Bootstrapping (decoder allow) held cost} (decoder allow) held cost
  let complete := {current with state := .Bootstrapping (finish (wrote allow)).after (packed held) cost}
  have list : (packed held).val = (frames bad).map frame := by simp [packed,values]
  have sound : ∀ f ∈ (packed held).val, tagged f ∧ room f decode := by
    rw [list]
    have one (x y : Std.U8) : tagged (frame (put x y)) := .inl rfl
    have marker : tagged (frame resize) := .inr (.inl rfl)
    cases bad <;> simp [frames,marker,one] <;>
      simp [room,event,put,resize,decode,frame,header,V2.parseOutput,Std.U64.max_eq]
  have bound : current.cursor.marker.val + (packed held).val.length ≤ Std.U64.max := by
    cases bad <;> simp [list,current,copy,a,waiting,frames,Std.U64.max_eq]
  obtain ⟨history,qs,r,next,calls,trace,dispatch,reflects,answer⟩ :=
    interleaved ⟨⟩ ⟨ok ()⟩ current _ (packed held) cost rfl chunk last rfl rfl (written allow) decode
      (reader allow) (wrote allow) rfl (finish (wrote allow)) rfl rfl (wrote allow) rfl rfl rfl rfl sound bound
  rw [list] at trace
  have stepsEq : qs = steps allow bad := by
    simp only [frames,List.map_cons] at trace
    cases trace with
    | stop => cases bad <;> rfl
    | pass _ tail =>
      rw [outputs tail (by cases bad <;> simp [frame,put,header])]
      cases bad <;> rfl
  subst qs
  exact ⟨r,next,calls,⟨first allow,held,cost,defer,values,history,dispatch⟩,answer,
    reflects.now,reflects.active,reflects.work,reflects.key,reflects.session,reflects.events⟩

theorem resumed (w : proto.message.Welcome) :
    ∃ next calls n, Execution true false (.Ok ()) next calls ∧
      operations next = [.write [120],.resize 20 5 0 0,.write [121]] ∧
      Sent (written true) (some session) [resized,sent] calls ∧
      next.open ⟨⟩ ⟨ok ()⟩ w = ok (some next.cursor,Handshake.put next w n) ∧
      next.cursor.incarnation = "one" ∧ position next = ⟨102,3⟩ := by
  obtain ⟨r,next,calls,path,answer,outcome⟩ := run true false
  have ready : V2.Client.Playable false (steps true false) [resized,sent] :=
    (V2.Client.playable false [resized,sent]).mpr rfl
  obtain ⟨ok,atEnd,actions⟩ := accepted (origin true) next (written true) calls (wrote true)
    (steps true false) r 41 ⟨102,3⟩ [resized,sent] outcome answer ready (by decide +kernel)
  obtain ⟨n,opened,_,key⟩ := Handshake.afterHeld ⟨⟩ ⟨Result.ok ()⟩ (origin true) next w
    (wrote true) (written true) calls (steps true false) outcome
  subst r
  exact ⟨next,calls,n,path,outcome.work,actions,opened,key,atEnd⟩

theorem rejected (shell : Shell) (outcome : Option Outcome) (x : Login) (conn : Connection) :
    (∃ why next calls fresh n,
      let r : Reply := .Err (.Desync why)
      Execution true true r next calls ∧
      position next = ⟨102,3⟩ ∧ Sent (written true) (some session) [resized,sent] calls ∧
      following shell r outcome = ok (.Fresh,{shell with reopen := false}) ∧
      Attachment.new ⟨⟩ ⟨ok ()⟩ = ok fresh ∧
      login ⟨⟩ ⟨ok ()⟩ true x fresh conn = ok ((1#u32,Handshake.cli true conn.welcome x fresh),Handshake.put fresh conn.welcome n) ∧
      (Handshake.cli true conn.welcome x fresh).resume = none) ∧
    (∃ why next calls,
      let r : Reply := .Err (.Protocol why)
      Execution false false r next calls ∧
      position next = ⟨101,3⟩ ∧ Sent (written false) (some session) [] calls ∧
      following shell r outcome = ok (.Failed (.Protocol why),shell)) := by
  constructor
  · obtain ⟨r,next,calls,path,answer,seen⟩ := run true true
    obtain ⟨why,rfl⟩ := answer.2.mpr rfl
    have fresh := Handshake.recovery ⟨⟩ ⟨ok ()⟩ _ _ answer (by decide +kernel) shell outcome x conn
    rw [ite_eq_left (answer.2.mp ⟨why,rfl⟩)] at fresh
    obtain ⟨proceed,f,n,new,login,resume⟩ := fresh
    exact ⟨why,next,calls,f,n,path,seen.now,seen.events,proceed,new,login,resume⟩
  · obtain ⟨r,next,calls,path,answer,seen⟩ := run false false
    have stop := Handshake.recovery ⟨⟩ ⟨ok ()⟩ _ _ answer (by decide +kernel) shell outcome x conn
    rw [ite_eq_right (by decide +kernel)] at stop
    obtain ⟨why,rfl,fatal⟩ := stop
    exact ⟨why,next,calls,path,seen.now,seen.events,fatal⟩

end Example
end NativeReceive

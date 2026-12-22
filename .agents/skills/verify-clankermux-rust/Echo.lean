import Accepted
import Reopen

open Aeneas Aeneas.Std Result client_step

namespace Handshake

private theorem eligible (x : Login) (s : Attachment H) (conn : Connection)
    {terminal} (active : s.state = .Streaming terminal)
    (current : conn.welcome.incarnation = s.cursor.incarnation)
    {before : entry.pages.Session} (valid : Pages.Valid before)
    (bound : s.cursor.marker.val ≤ (Pages.coords before.body).marker) :
    entry.opening.offer ⟨conn.welcome.incarnation⟩ (input true conn.welcome x s) before =
      ok (.Ok (some ⟨s.cursor.offset,s.cursor.marker⟩)) := by
  obtain ⟨answer,offered,choice⟩ := OpenProof.proposal valid conn.welcome.incarnation (input true conn.welcome x s)
  rw [offered]
  cases answer <;> simp [OpenProof.input,input,cli,live,active,send,current,V2.Opening.candidate,
    Nat.not_lt.mpr bound] at choice
  obtain ⟨pos,rfl,chosen⟩ := choice
  simp [OpenProof.cursor,StreamProof.cursor] at chosen
  rw [← UScalar.eq_of_val_eq chosen.1,← UScalar.eq_of_val_eq chosen.2]

theorem echo {H : Type} (h : Handler H) (d : core.default.Default H)
    (x : Login) (s : Attachment H) (conn : Connection) (factory : Factory H)
    {terminal} (active : s.state = .Streaming terminal)
    (current : conn.welcome.incarnation = s.cursor.incarnation)
    (target : s.session.map (·.id) = some x.opts.session)
    {before after : entry.pages.Session} (valid : Pages.Valid before) (later : Pages.Valid after)
    (lookup : before.id = x.opts.session) (same : after.id = before.id)
    {old new c k xs ms ys ns} (first : before.body = .Live old) (last : after.body = .Live new)
    (initial : Reachable c k xs ms old.stream) (bound : s.cursor.marker.val ≤ ms.length)
    (growth : Reconnect.Grows old.stream xs ms new.stream ys ns)
    (receive : entry.proto.message.Session → client.proto.message.Session)
    (key : ∀ i, (receive i).id = i.id) (seed : entry.proto.message.StreamCursor) :
    let task : entry.opening.Task := ⟨1#u32,seed,none⟩
    let history := StreamProof.history ys ns
    let pos : entry.proto.message.StreamCursor := ⟨s.cursor.offset,s.cursor.marker⟩
    ∃ n, login h d true x s conn = ok ((1#u32,cli true conn.welcome x s),put s conn.welcome n) ∧
      (cli true conn.welcome x s).resume = some s.cursor ∧
      entry.opening.offer ⟨conn.welcome.incarnation⟩ (input true conn.welcome x s) before = ok (.Ok (some pos)) ∧
      match history.bootstrap (history.minimumTail c.val k.val) (some (saved s.cursor).cursor) with
      | .snapshot _ => task.start after (some pos) = ok (false,task)
      | .resume chosen => ∃ info : entry.proto.message.Session,
        chosen = (saved s.cursor).cursor ∧ Pages.project info = (Pages.full after).view false ∧
        task.start after (some pos) = ok (true,⟨1#u32,pos,
          some (.Attached,1#u32,⟨pos.offset,pos.marker,info.cols,info.rows,info,none⟩)⟩) ∧
        s.session.map (·.id) = some (receive info).id ∧
        (put s conn.welcome n).attached h d
          ⟨pos.offset,pos.marker,info.cols,info.rows,receive info,none⟩ factory =
          ok (.Ok (),{put s conn.welcome n with session := some (receive info)},factory) := by
  intro task history pos
  obtain ⟨n,call,_⟩ := submitted h d true x s conn
  have offer := eligible x s conn active current valid (by rw [first,Pages.history initial]; exact bound)
  refine ⟨n,call,by simp [cli,live,active],offer,?_⟩
  have started := OpenProof.resumeLater valid (input true conn.welcome x s) conn.welcome.incarnation offer last later
    first initial growth task
  dsimp only at started
  have cursor : Option.map OpenProof.cursor (some pos) = some (saved s.cursor).cursor := rfl
  rw [cursor] at started
  cases result : history.bootstrap (history.minimumTail c.val k.val) (some (saved s.cursor).cursor) with
  | snapshot cut => rw [result] at started; exact started
  | resume chosen =>
    rw [result] at started
    obtain ⟨cursor,info,proposal,atCursor,view,sent⟩ := started
    cases Option.some.inj proposal
    refine ⟨info,atCursor.symm,view,sent,?_,?_⟩
    · have id : info.id = after.id := congrArg V2.Session.id view
      rw [target,key,id,same,lookup]
    · rw [resume h d _ _ _ rfl]
      simp [put,state,active,V2.Client.Handshake.decision,recorded,current,pos]

end Handshake

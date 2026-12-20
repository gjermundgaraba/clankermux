import Process

open Aeneas Aeneas.Std Result entry proto.message
open V2.Opening
namespace OpenProof

theorem accepted {n id} (claimed : RegistryIds.After n id)
    (s : pages.Session) (p : Open) (peer : ClientPeer)
    (clock : String) (sender : Std.U64) (same : s.id = p.session)
    (space : s.attached.val.length < Std.Usize.max)
    (text : peer.name.utf8ByteSize ≤ Std.U32.max)
    (version : peer.version.utf8ByteSize ≤ Std.U32.max)
    (reg : activation.Registry) (channel : Std.U32)
    {running resume a} (admitted : Observed p running id resume (.ok a)) :
    let info := register (Registry.reservation n) ⟨peer.name, peer.version⟩ a.readOnly clock
    ∃ u row limit,
      gate.registry_ids.allocate id = ok id ∧
      opening.register s id p peer clock sender false = ok ((id, sender, false), u) ∧ u.id = a.session ∧
      u.attached.val = s.attached.val ++ [row] ∧ row.id = id ∧
      Pages.attachment (Pages.viewer row) = info ∧
      (Pages.full u).attachments = (Pages.full s).attachments ++ [info] ∧
      activation.begin reg id channel resume =
        ok (⟨id, channel, false, false, limit, ⟨0#u64, 0#u64⟩, none, none, false, alloc.vec.Vec.new _⟩, resume) ∧
      limit.val = min reg.config.limits.max_frame.val Std.Usize.max ∧
      a.resume = resume.map cursor ∧
      ∀ ended finished, ∃ h,
        gate.opened.create ⟨u.id⟩ id (gated p) sender ended finished = ok h ∧ h.id = id ∧ h.close = sender ∧
        _root_.Admission.handle (channelHandle h) = {a.handle with finished, ending := ended} := by
  obtain ⟨o, admitted, _, eq, session, ro, cursor, _⟩ := admitted
  cases eq
  obtain ⟨u, row, reserve, entered, sid, rows, eq, projected, full⟩ :=
    inserted s p peer claimed clock sender space text version
  obtain ⟨limit, call, max⟩ := ActivationProof.initial reg id channel resume
  have key := sid.trans same
  refine ⟨u, row, limit, reserve, entered, key.trans session.symm, rows, eq, by rw [ro]; exact projected,
    by rw [ro]; exact full, call, max, cursor, ?_⟩
  intro ended finished
  obtain ⟨h, make, number, route, result⟩ := handle u p id sender ended finished
  exact ⟨h, make, number, route, by simp [result, key, V2.Opening.Admission.handle, session, ro]⟩

theorem grow {p : Open} {offered latest seq : Nat} (token : String)
    (chosen : candidate token latest (input p).resume = .ok (some ⟨offered, seq⟩)) :
    seq ≤ latest := by
  cases h : (input p).resume with
  | none => simp [h, candidate] at chosen
  | some r =>
    simp [h, candidate] at chosen
    split_ifs at chosen <;> simp_all

theorem resumeLater {before after : pages.Session} (h : Pages.Valid before)
    (p : Open) (token : String) {proposal : Option StreamCursor}
    (offered : opening.offer ⟨token⟩ p before = ok (.Ok proposal))
    {l} (live : after.body = .Live l) (valid : Pages.Valid after)
    {c k ys ns old xs ms} (previous : before.body = .Live old)
    (first : Reachable c k ys ns old.stream)
    (actions : Reconnect.Grows old.stream ys ns l.stream xs ms) (t : opening.Task) :
    let history := StreamProof.history xs ms
    match history.bootstrap (history.minimumTail c.val k.val) (proposal.map cursor) with
    | .snapshot _ => t.start after proposal = ok (false, t)
    | .resume chosen => ∃ pos info,
      proposal = some pos ∧ cursor pos = chosen ∧ Pages.project info = (Pages.full after).view false ∧
      t.start after proposal = ok (true, { t with cursor := pos, packet := some (.Attached, t.channel,
         ⟨pos.offset, pos.marker, info.cols, info.rows, info, none⟩) }) := by
  obtain ⟨r, aligned⟩ := Reconnect.growth first (Reconnect.endReady first) actions
  have monotone : (Pages.coords before.body).marker ≤ ms.length := by
    rw [previous, Pages.history first]
    exact aligned.valid
  have fits := valid.offset
  rw [live, Pages.history r] at fits
  apply later live valid r
  · change xs.length ≤ Std.U64.max at fits
    scalar_tac
  obtain ⟨o, call, choice⟩ := OpenProof.proposal h token p
  have eq := ok_injective (call.symm.trans offered)
  subst o
  intro pos atPos
  rw [Option.mem_def.mp atPos] at choice
  exact Nat.le_trans (grow (p := p) token choice) monotone

end OpenProof

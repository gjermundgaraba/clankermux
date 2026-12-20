import SnapshotCapture
import SnapshotTransferProof

open Aeneas Aeneas.Std Result SnapshotTransferProof V2.SnapshotTransfer

namespace SnapshotCapture

def atCut (t : transfer.Task) (x : Taken) : transfer.Task :=
  {t with cursor := ⟨x.2.1.offset, x.2.1.marker⟩}

theorem handoff (t : transfer.Task) (x : Taken) (gap : Option Std.U64)
    {encodes screen view} (captured : V2.SnapshotCapture.Coherent encodes screen view (observe x))
    (room : Room x.1.slice 10#usize)
    (positive : 0 < t.max_frame.val)
    (fits : x.1.val.length + min t.max_frame.val 65536 ≤ Std.Usize.max)
    (space : t.writer.val.length + x.1.val.length + 3 ≤ Std.Usize.max) :
    let capturedCut := observe x
    let task := atCut t x
    (Server.boundary capturedCut.bytes = .error .internal ∧
      ∃ message, transfer.boundary x.1 = ok (.Err (.Frame (.Error .Internal message)))) ∨
    ∃ (r : Std.Usize) (n : Std.U64) (u : transfer.Task),
      Server.boundary capturedCut.bytes = .ok r.val ∧
      transfer.boundary x.1 = ok (.Ok r) ∧
      transfer.advertise x.1 task.cursor x.2.2 = ok (task.cursor, x.2.2, some n) ∧
      n.val = capturedCut.bytes.length ∧ capturedCut.session = view.view false ∧
      task.begin x.1 r gap = ok u ∧ (∃ raw, Served u raw) ∧
      ∀ raw, Served u raw →
        ∃ frames, Complete (capturedCut.image r.val) t.max_frame.val frames ∧
          some (Frame.attached capturedCut.session.cursor n.val) ::
            (((u.writer.val.drop t.writer.val.length).map Sum.inl ++ raw).map
              (project t.channel)) = frames.map some ∧
          frames.flatMap Frame.payload = capturedCut.bytes ∧
          encodes screen ⟨capturedCut.session.cols, capturedCut.session.rows⟩ capturedCut.bytes := by
  intro capturedCut task
  obtain ⟨result, message, scan, model, rust⟩ := boundary x.1 room
  cases result with
  | none => exact .inl ⟨model, message, rust⟩
  | some ready =>
    have valid : readyEnd (octets x.1.val) ≠ none := by rw [← scan]; simp
    obtain ⟨r, n, u, call, ad, beginTransfer, finite, all⟩ :=
      complete task x.1 x.2.2 gap room valid positive fits space
    have same : ready = r := by cases ok_injective (rust.symm.trans call); rfl
    subst ready
    obtain ⟨m, shown, length⟩ := advertise x.1 task.cursor x.2.2
    have eq : m = n := Option.some.inj (Prod.mk.inj (Prod.mk.inj (ok_injective (shown.symm.trans ad))).2).2
    subst m
    refine .inr ⟨r, n, u, model, call, ad, length, captured.metadata, beginTransfer, finite, ?_⟩
    intro raw served
    obtain ⟨frames, lawful, same⟩ := all raw served
    have cursor : cut task = capturedCut.session.cursor := by
      change (observe x).cursor = (observe x).session.cursor
      rw [captured.metadata]; exact captured.position
    have full : Complete (capturedCut.image r.val) t.max_frame.val frames := lawful
    obtain ⟨_, bytes, encoded, _⟩ := captured.transfer full
    rw [cursor] at same
    exact ⟨frames, full, same, bytes, encoded⟩

end SnapshotCapture

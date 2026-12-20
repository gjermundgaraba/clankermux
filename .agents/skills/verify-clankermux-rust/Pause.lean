import WriterRecovery

open Aeneas Aeneas.Std Result
open V2.Serve V2.SnapshotTransfer SnapshotTransferProof

namespace WriterServeProof

def partialFront (t : transfer.Task) (n : Std.U64) (chunks : List (Slice Std.U8)) :=
  Frame.attached (cut t) n.val :: chunks.map (fun s => Frame.snapshot (octets s.val))

theorem pauseBefore {T : Type} (t : transfer.Task) (b : Bytes) (session : T) (gap : Option Std.U64)
    (room : Room b.slice 10#usize) (valid : readyEnd (octets b.val) ≠ none)
    (positive : 0 < t.max_frame.val)
    (space : t.writer.val.length + b.val.length < Std.Usize.max) :
    ∃ (r : Std.Usize) (n : Std.U64) (out : transfer.Writer) (chunks : List (Slice Std.U8)),
      transfer.boundary b = ok (.Ok r) ∧
      transfer.advertise b t.cursor session = ok (t.cursor, session, some n) ∧
      t.begin b r gap = ok { t with writer := out, snapshot := some ⟨b, r, 0#usize, gap.isSome⟩ } ∧
      Started (image t b r) t.max_frame.val (startFrames (cut t) n.val chunks) ∧
      ∀ (front : List (Slice Std.U8)) next rest, chunks = front ++ next :: rest →
        ∀ (w : writer.Writer) (ready : Signal transfer.Ending → Prop) e,
        V2.Writer.highWater < w.queued.val → ready (.close e) →
        let seen := partialFront t n front
        chunkPaused w = ok true ∧ Wins ready .awaitDrain (.close e) (.stop e) ∧
        transfer.boot_result (.Err (ending e)) = ok (some (ending e)) ∧
        (t.writer.val ++ front.map (packet .Snapshot t.channel)) <+: out.val ∧
        seen.flatMap Frame.payload <+: (octets b.val).take r.val ∧
        Frame.ready ∉ seen ∧ Frame.done ∉ seen ∧ ∀ event, Frame.stream event ∉ seen := by
  obtain ⟨r, n, out, chunks, scan, ad, begin, order, _, legal⟩ :=
    start t b session gap room valid positive space
  refine ⟨r, n, out, chunks, scan, ad, begin, legal, ?_⟩
  intro front next rest split w ready e high close seen
  obtain ⟨paused, wins, _⟩ := interrupted w high close
  refine ⟨paused, wins, bootstrap _, ?_, ?_, ?_⟩
  · rw [order, split, List.map_append, ← List.append_assoc]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · change seen.flatMap Frame.payload <+: (image t b r).bytes.take (image t b r).ready
    rw [← legal.frontier.1]
    have pre : seen <+: startFrames (cut t) n.val chunks := by
      rw [split]
      simp [seen, partialFront, startFrames, List.append_assoc]
    obtain ⟨tail, eq⟩ := pre
    exact ⟨tail.flatMap Frame.payload, by rw [← List.flatMap_append, eq]⟩
  · simp [seen, partialFront]

end WriterServeProof

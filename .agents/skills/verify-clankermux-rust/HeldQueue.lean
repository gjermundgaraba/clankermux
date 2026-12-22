import HeldPrefix

open Aeneas Aeneas.Std Result
open client
namespace HeldQueue

abbrev cost (fs : List Frame) := V2.Client.charge 40 (fs.map Bootstrap.len)

private theorem crossing {frames : List Frame} (over : V2.Client.heldLimit < cost frames) :
    ∃ prior f rest, frames = prior ++ f :: rest ∧ cost prior ≤ V2.Client.heldLimit ∧
      V2.Client.heldLimit < cost (prior ++ [f]) := by
  induction frames using List.reverseRecOn with
  | nil => simp [cost,V2.Client.charge] at over
  | append_singleton init last ih =>
    by_cases high : V2.Client.heldLimit < cost init
    · obtain ⟨prior,f,rest,eq,small,large⟩ := ih high
      exact ⟨prior,f,rest ++ [last], by rw [eq]; simp, small,large⟩
    · exact ⟨init,last,[],rfl,Nat.le_of_not_lt high,over⟩

variable {H : Type} (s : HeldPrefix.Client H) (dec : HeldPrefix.Decoder H)
  (t : client_step.Terminal H)

def empty : Record := ⟨.new _, none⟩

def stored (v : alloc.vec.Vec Frame) (n : Std.Usize) :=
  {s with state := .Bootstrapping dec v n}

structure Stored (fs : List Frame) (v : alloc.vec.Vec Frame) (n : Std.Usize) : Prop where
  calls : Bootstrap.Defers ⟨⟩ ⟨ok t⟩ empty s fs (stored s dec v n)
  order : v.val = fs
  exactCost : n.val = cost fs
  within : cost fs ≤ V2.Client.heldLimit

def Overflow (fs : List Frame) : Prop :=
  ∃ earlier f later v n, fs = earlier ++ f :: later ∧
    Stored s dec t earlier v n ∧ V2.Client.heldLimit < cost (earlier ++ [f]) ∧
    (stored s dec v n).handle ⟨⟩ ⟨ok t⟩ f empty =
      ok (.Err (.Desync ""),{s with state := .Ended (match dec.into with
        | .Ok term => some term | .Err _ => none)}, empty)

private theorem storeFrames (boot : s.state = .Bootstrapping dec (.new _) 0#usize)
    {fs} (tags : ∀ f ∈ fs, Bootstrap.tagged f)
    (queue : Bootstrap.QueueStart [] fs) (fits : cost fs ≤ V2.Client.heldLimit) :
    ∃ v n, Stored s dec t fs v n := by
  obtain ⟨_,v,n,deferred,_,_,eq,amount,rfl⟩ :=
    Bootstrap.accumulate ⟨⟩ ⟨ok t⟩ Bootstrap.limits.2.2 (by scalar_tac) s dec _ _ boot
      (by simp [V2.Client.charge,Bootstrap.lengths]) fs tags (by simpa using queue)
      (by simpa using fits) empty
  have same : v.val = fs := by simpa using eq
  exact ⟨v,n,deferred,same,by simpa [Bootstrap.lengths,same] using amount,fits⟩

theorem enqueue (boot : s.state = .Bootstrapping dec (.new _) 0#usize)
    {fs p events} (pairs : List.Forall₂ (HeldPrefix.Matches p) fs events)
    (queue : Bootstrap.QueueStart [] fs) :
    if cost fs ≤ V2.Client.heldLimit then ∃ v n, Stored s dec t fs v n
    else Overflow s dec t fs := by
  have valid : ∀ f ∈ fs, Bootstrap.tagged f ∧ Bootstrap.len f ≤ 1048576 := by
    clear queue
    induction pairs with
    | nil => simp
    | cons head _ ih => exact List.forall_mem_cons.mpr ⟨⟨⟨_,head.kind⟩,head.length⟩,ih⟩
  split
  · exact storeFrames s dec t boot (fun f mem => (valid f mem).1) queue (by assumption)
  · rename_i over
    obtain ⟨prior, f, rest, rfl, fits, high⟩ := crossing (Nat.lt_of_not_le over)
    have first : Bootstrap.QueueStart [] prior := by
      cases prior <;> simp_all [Bootstrap.QueueStart]
    obtain ⟨v,n,good⟩ := storeFrames s dec t boot (fun a h => (valid a (by simp [h])).1) first fits
    obtain ⟨⟨kind,tag⟩,len⟩ := valid f (by simp)
    have hold : kind ≠ .output ∨ v.val ≠ [] := by
      rw [good.order]
      cases prior <;> simp [Bootstrap.QueueStart, tag] at queue ⊢
      intro eq
      rw [eq] at queue
      contradiction
    have room : Bootstrap.len f + (40#usize).val ≤ Std.Usize.max := by scalar_tac
    have recorded : n.val = V2.Client.charge (40#usize).val (Bootstrap.lengths v) := by
      rw [Bootstrap.lengths, good.order]; exact good.exactCost
    have small : n.val ≤ V2.Client.heldLimit := good.exactCost.trans_le fits
    rcases Bootstrap.buffered ⟨⟩ ⟨ok t⟩ Bootstrap.limits.2.2 (by scalar_tac)
      (stored s dec v n) dec v n rfl f tag recorded small room hold empty with
      ⟨_,fail⟩ | ⟨_,_,_,_,read,amount,bound⟩
    · refine ⟨prior,f,rest,v,n,rfl,good,high,?_⟩
      cases choice : dec.into <;> rw [choice] at fail <;> exact fail
    · rw [amount, Bootstrap.lengths, read, good.order] at bound
      exact False.elim (Nat.not_le_of_lt high bound)

end HeldQueue

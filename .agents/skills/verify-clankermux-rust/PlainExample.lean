import RecordText
import V2.TailRules

open Aeneas Aeneas.Std Result

namespace PlainExample

def request : text_filter.proto.message.TailParams :=
  ⟨Record.Example.id, 5#u64, some 8#u64⟩

theorem tail :
    ∃ s limit budget cap stop a b prev init i mid n final,
      Reachable 8#usize 4#usize FrameExample.bytes FrameExample.markers s ∧
      text_filter.limit request 4104#u64 = ok (.Ok (limit,budget)) ∧
      entry.proto.limits.cap limit = ok cap ∧
      (withSplit s 3).offset = ok stop ∧
      (withSplit s 3).read_slices request.after stop = ok (some (a,b)) ∧
      (withSplit s 3).byte_before request.after = ok prev ∧
      entry.read.Filter.new prev false = ok init ∧
      Tail.fast init a 0#usize cap budget = ok (i,mid) ∧
      Tail.fast mid b i cap budget = ok (n,final) ∧ n.val = 8 ∧
      ∀ f : text_filter.Filter,
        TailCaller.View (text_filter.live request stop s.start { f with out := final.out } ⟨n,false⟩)
          (.ok ⟨"fghijklm",5,13,true,false⟩) := by
  obtain ⟨s, r⟩ := FrameExample.history
  have width : 4104 ≤ Std.Usize.max := by scalar_tac
  have size : (8#usize).val = 8 := by scalar_tac
  have start : s.start.val = 5 := by
    rw [(byteCursors r).2.1, size]
    rfl
  have h := Tail.plainPage r (by simp [FrameExample.bytes, UScalar.inBounds]) 3 request
    (by decide +kernel) (by rw [start]; decide +kernel) (by decide +kernel)
    4104#u64 true (by decide +kernel)
    (by change 8 ≤ Std.Usize.max; omega)
    (by decide +kernel)
    (by change 13 - 5 ≤ min 4104 Std.Usize.max - 4096; omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,limit,cap,_,stop,read,prev,init,_,left,_,right,nv,view⟩ := h
  rw [size, V2.cap, min_eq_left (show (4104#u64).val ≤ Std.Usize.max from width)] at view
  exact ⟨s,_,_,_,_,_,_,_,_,_,_,_,_,r,limit,cap,stop,read,prev,init,left,right,nv,view⟩

open logcheck

def marker := some (log.Marker.Found ⟨.Code 7#i32, 2#u64, false, false⟩)
def saved : std.path.Path := .Ok ⟨.Ok 2#u64, [65#u8,66#u8], none⟩
def params : proto.message.RecordParams := ⟨Record.Example.id,0#u64,some 2#u64⟩

theorem record :
    ∃ reply init n final,
      read.record (Follow.registry Record.Example.id marker saved 4098#u64) params ⟨n⟩ = ok (.Ok reply) ∧
      let i := reply.tail.text
      entry.read.Filter.new i.previous i.cut = ok init ∧
      init.plain_window i.data.deref 0#usize i.max i.budget = ok (n,final) ∧
      n.val = 2 ∧ final.out = "AB" ∧ Record.filterText reply = ⟨.code 7,2,⟨"AB",0,2,true,false⟩⟩ := by
  have width : 4098 ≤ Std.Usize.max := by scalar_tac
  have fits : params.session.toByteArray.size ≤ Std.U32.max := by rw [U32.max_eq]; decide
  have h := Record.recordPlain marker saved 4098#u64 params fits
    (e := .code 7) (w := ⟨none,[65,66],0,2,false⟩)
    rfl (by unfold Record.Plain; decide +kernel)
    (by change 2 ≤ min 4098 Std.Usize.max - 4096; omega)
  obtain ⟨reply,_,n,_,call,_,init,plain,nv,joined,observed,_⟩ := h
  change V2.Recorded.record _ _ _ _ (min 4098 Std.Usize.max - 4096) = _ at observed
  rw [min_eq_left width] at observed
  have expected : Record.filterText reply = ⟨.code 7,2,⟨"AB",0,2,true,false⟩⟩ :=
    (Except.ok.inj observed).symm
  exact ⟨reply,_,n,_,call,init,plain,nv,
    congrArg (fun r : V2.Recorded => r.tail.text) (joined.symm.trans expected),expected⟩

end PlainExample

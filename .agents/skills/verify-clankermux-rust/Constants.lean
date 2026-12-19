import Wire.Funs
import V2.Limits

open Aeneas Aeneas.Std Result
namespace Limits

def project (l : proto.limits.Limits) : V2.Limits where
  maxFrame := l.max_frame.val
  controlBody := l.control_body.val
  ring := l.ring.val
  inputQueue := l.input_queue.val
  scrollback := l.scrollback.val
  continuation := l.continuation.val
  label := l.label.val
  text := l.text.val
  markers := l.markers.val
  records := l.records.val
  commands := l.commands.val
  page := l.page.val
  helloTimeout := l.hello_timeout.val
  removeGrace := l.remove_grace.val
  events := l.events.val
  attachments := l.attachments.val

theorem defaults :
    ∃ l, proto.limits.Limits.Insts.CoreDefaultDefault.default = ok l ∧ project l = V2.Limits.defaults := by
  unfold proto.limits.Limits.Insts.CoreDefaultDefault.default proto.limits.MIB
  repeat erw [bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem version : proto.VERSION.val = V2.protocolVersion := by
  unfold proto.VERSION
  rfl

theorem header : proto.frame.HEADER_LEN.val = V2.headerLen := by
  unfold proto.frame.HEADER_LEN
  rfl

theorem offset : proto.frame.OUTPUT_OFFSET_LEN.val = V2.outputOffsetLen := by
  unfold proto.frame.OUTPUT_OFFSET_LEN
  rfl

theorem tail : ∃ n, proto.message.TAIL_MAX_BYTES = ok n ∧ n.val = V2.tailMaxBytes := by
  unfold proto.message.TAIL_MAX_BYTES
  exact ⟨_, rfl, rfl⟩

end Limits

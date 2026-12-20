module
@[expose] public section

namespace V2

def protocolVersion : Nat := 2

def headerLen : Nat := 10
def outputOffsetLen : Nat := 8
def tailMaxBytes : Nat := 65536

def cap (limit usizeMax : Nat) := min limit usizeMax

structure Limits where
  maxFrame : Nat
  controlBody : Nat
  ring : Nat
  inputQueue : Nat
  scrollback : Nat
  continuation : Nat
  label : Nat
  text : Nat
  markers : Nat
  records : Nat
  commands : Nat
  page : Nat
  helloTimeout : Nat
  removeGrace : Nat
  events : Nat
  attachments : Nat
  deriving DecidableEq, Repr

def Limits.defaults : Limits where
  maxFrame := 1048576
  controlBody := 65536
  ring := 4194304
  inputQueue := 1048576
  scrollback := 10485760
  continuation := 8388608
  label := 256
  text := 2048
  markers := 1024
  records := 187
  commands := 64
  page := 32
  helloTimeout := 10000
  removeGrace := 10000
  events := 4096
  attachments := 16

inductive LimitUnit where
  | bytes | count | milliseconds

def Limits.rows (limits : Limits) : List (String × Nat × LimitUnit) := [
    ("max_frame", limits.maxFrame, .bytes),
    ("control_body", limits.controlBody, .bytes),
    ("ring", limits.ring, .bytes),
    ("input_queue", limits.inputQueue, .bytes),
    ("scrollback", limits.scrollback, .bytes),
    ("continuation", limits.continuation, .bytes),
    ("label", limits.label, .bytes),
    ("text", limits.text, .bytes),
    ("markers", limits.markers, .count),
    ("records", limits.records, .count),
    ("commands", limits.commands, .count),
    ("page", limits.page, .count),
    ("hello_timeout", limits.helloTimeout, .milliseconds),
    ("remove_grace", limits.removeGrace, .milliseconds),
    ("events", limits.events, .count),
    ("attachments", limits.attachments, .count)]

theorem Limits.outputRoom : outputOffsetLen < defaults.maxFrame := by decide

theorem Limits.controlFits : defaults.controlBody ≤ defaults.maxFrame := by decide

theorem Limits.frameFits32 : defaults.maxFrame ≤ 2^32 - 1 := by decide

end V2

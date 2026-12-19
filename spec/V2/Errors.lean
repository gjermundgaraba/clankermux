namespace V2

inductive ErrorCode where
  | protocolError | versionMismatch | invalidRequest | limitExceeded
  | noSuchSession | noSuchAttachment | notRunning | running | signalFailed
  | engineMismatch | channelInUse | readOnly | inputOverflow | tooSlow
  | cancelled | scopeUnavailable | internal
  deriving DecidableEq, Repr

namespace ErrorCode

def all : List ErrorCode :=
  [.protocolError, .versionMismatch, .invalidRequest, .limitExceeded,
   .noSuchSession, .noSuchAttachment, .notRunning, .running, .signalFailed,
   .engineMismatch, .channelInUse, .readOnly, .inputOverflow, .tooSlow,
   .cancelled, .scopeUnavailable, .internal]

def name : ErrorCode → String
  | .protocolError => "protocol_error"
  | .versionMismatch => "version_mismatch"
  | .invalidRequest => "invalid_request"
  | .limitExceeded => "limit_exceeded"
  | .noSuchSession => "no_such_session"
  | .noSuchAttachment => "no_such_attachment"
  | .notRunning => "not_running"
  | .running => "running"
  | .signalFailed => "signal_failed"
  | .engineMismatch => "engine_mismatch"
  | .channelInUse => "channel_in_use"
  | .readOnly => "read_only"
  | .inputOverflow => "input_overflow"
  | .tooSlow => "too_slow"
  | .cancelled => "cancelled"
  | .scopeUnavailable => "scope_unavailable"
  | .internal => "internal"

def keepsAttachment : ErrorCode → Bool
  | .readOnly | .notRunning | .inputOverflow => true
  | _ => false

theorem listed (e : ErrorCode) : e ∈ all := by cases e <;> decide

theorem uniqueNames : (all.map name).Nodup := by decide

theorem keeps_iff (e : ErrorCode) :
    e.keepsAttachment = true ↔ e = .readOnly ∨ e = .notRunning ∨ e = .inputOverflow := by
  cases e <;> decide

end ErrorCode
end V2

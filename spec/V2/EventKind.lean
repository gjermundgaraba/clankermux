namespace V2

inductive EventKind where
  | sessionCreated | sessionChanged | sessionExited | sessionRemoved | programStatusChanged | programStatusRemoved | bell | notification | progress | commandStarted | commandEnded | attachmentOpened | attachmentClosed
  deriving DecidableEq, Repr

def EventKind.all : List EventKind :=
  [.sessionCreated, .sessionChanged, .sessionExited, .sessionRemoved, .programStatusChanged, .programStatusRemoved, .bell, .notification, .progress, .commandStarted, .commandEnded, .attachmentOpened, .attachmentClosed]

def EventKind.name : EventKind → String
  | .sessionCreated => "session_created"
  | .sessionChanged => "session_changed"
  | .sessionExited => "session_exited"
  | .sessionRemoved => "session_removed"
  | .programStatusChanged => "program_status_changed"
  | .programStatusRemoved => "program_status_removed"
  | .bell => "bell"
  | .notification => "notification"
  | .progress => "progress"
  | .commandStarted => "command_started"
  | .commandEnded => "command_ended"
  | .attachmentOpened => "attachment_opened"
  | .attachmentClosed => "attachment_closed"

end V2

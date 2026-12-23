# clankermux protocol, version 2

A terminal multiplexer daemon with flat sessions, one PTY each. Clients and
server embed the same pinned libghostty-vt build. A client attaches by
decoding a Ghostty binary snapshot, then feeds raw PTY bytes to its own
terminal. The server is the only writer to a PTY.

## Conventions

- Integers in [frame headers](spec/V2/Wire.lean) and raw payloads, including
  the [OUTPUT offset](spec/V2/Output.lean), are unsigned little-endian.
- JSON payloads are UTF-8 objects. Strict in, open out: a payload a
  client sends (`HELLO`, `REQUEST` and every method's `params`, `OPEN`,
  `VIEWPORT`, and the objects inside them) holds only the fields this
  document defines, and the server refuses any other with
  `invalid_request`. A payload the server sends may gain fields; a client
  ignores the ones it does not know. That covers fields: a new value of
  an enumerated field (an error code, a reason, a status) is a protocol
  change.
- `base64` fields are standard base64 with padding.
- Byte sizes are in bytes. `MiB` is 1,048,576 bytes. Durations in JSON
  are integer milliseconds.
- The engine id is an opaque string naming the libghostty-vt build, compared
  for exact equality: `ghostty-vt@` and the vendored libghostty-vt release
  version, such as `ghostty-vt@1.1.0`.
- `cargo xtask protocol` renders `rule` regions from
  [Lean exports](spec/README.md#where-to-change-an-exported-fact).
  The Rust catalog behind `describe` supplies the default limit descriptions
  and the other marked tables. The prose defines the remaining behavior.

## Framing

<!-- generated: rule header -->
Every frame is a 10-byte header followed by `length` payload bytes. [Lean rule](spec/V2/Wire.lean)

| Offset | Size | Field     | Meaning |
| ------ | ---- | --------- | ------- |
| 0      | 1    | `type`    | Frame type, see below |
| 1      | 1    | `flags`   | Reserved, send 0, ignore on receipt |
| 2      | 4    | `channel` | 0 for control; an attachment otherwise |
| 6      | 4    | `length`  | Payload length, at most `limits.max_frame` |
<!-- end generated -->

The high bit of `type` is set on frames the server sends. The frame table
comes from the Rust catalog. `cargo xtask protocol --check` compares it
with the [Lean frame export](spec/V2/frames.json).

<!-- generated: frames -->
| Type   | Direction | Channel | Payload | Name |
| ------ | --------- | ------- | ------- | ---- |
| `0x01` | client    | 0       | JSON    | `HELLO` |
| `0x02` | client    | 0       | JSON    | `REQUEST` |
| `0x10` | client    | n       | JSON    | `OPEN` |
| `0x11` | client    | n       | raw     | `INPUT` |
| `0x12` | client    | n       | JSON    | `VIEWPORT` |
| `0x13` | client    | n       | empty   | `CLOSE` |
| `0x81` | server    | 0       | JSON    | `WELCOME` |
| `0x82` | server    | 0       | JSON    | `REPLY` |
| `0x83` | server    | 0       | JSON    | `EVENT` |
| `0x8F` | server    | 0 or n  | JSON    | `ERROR` |
| `0x90` | server    | n       | JSON    | `ATTACHED` |
| `0x91` | server    | n       | raw     | `SNAPSHOT` |
| `0x92` | server    | n       | empty   | `SNAPSHOT_READY` |
| `0x93` | server    | n       | empty   | `SNAPSHOT_END` |
| `0x94` | server    | n       | raw     | `OUTPUT` |
| `0x95` | server    | n       | JSON    | `RESIZED` |
| `0x96` | server    | n       | JSON    | `EXITED` |
| `0x97` | server    | n       | JSON    | `GAP` |
| `0x99` | server    | n       | JSON    | `CLOSED` |
<!-- end generated -->

Channels `1` to `2^32-1` are chosen by the client, one per attachment. A
channel is in use from `OPEN` until the server's `CLOSED`, or an `ERROR`
that ends the attachment (see Errors).

Connection errors: an unknown type, a length above `limits.max_frame`, a
type on the wrong channel (`HELLO` or `REQUEST` on `n`, an attachment type
on 0), a JSON payload above `limits.control_body`, any frame but `HELLO`
before `WELCOME`, or a second `HELLO`. The server sends `ERROR
protocol_error` on channel 0 and closes the connection. A frame other
than `OPEN` on a channel that is not in use is dropped.

## Handshake

The client sends `HELLO` within `limits.hello_timeout` of connecting, else
the server closes the connection. The server answers `WELCOME`, or `ERROR
version_mismatch` and then closes the connection. A `HELLO` that is not a
JSON object is a `protocol_error`; one of version 2 with a field missing,
mistyped or undefined gets `ERROR invalid_request` without `id`, and the
connection closes.

`HELLO`

<!-- generated: type Hello -->
| Field          | Type            | Meaning |
| -------------- | --------------- | ------- |
| `version`      | int             | Always 2. |
| `client`       | {name, version} | Informational. |
| `engine`       | string?         | Engine id; absent for control-only clients. |
| `capabilities` | string[]?       | Capability ids; version 2 defines none. |
<!-- end generated -->

`WELCOME`

<!-- generated: type Welcome -->
| Field          | Type            | Meaning |
| -------------- | --------------- | ------- |
| `version`      | int             | Always 2. |
| `server`       | {name, version} | |
| `engine`       | string          | Engine id of the server. |
| `incarnation`  | string          | UUID, new on every server start. |
| `capabilities` | string[]        | Unknown ids are ignored. |
| `limits`       | Limits          | The server's limits. |
<!-- end generated -->

The engine id is compared at `OPEN`, not at `HELLO`.
The server capability `active-size` enables [viewport intent](#size).
It does not require a matching `HELLO` capability.

## Control

`REQUEST` is `{id, method, params}`. The server answers `REPLY {id, result}`
or `ERROR {id, code, message}`. `id` is a client-chosen integer, not reused
on the connection while its request is pending. The server starts requests
on each connection in order and sends replies and events as it produces
them. Match replies by `id`, not by position. Later requests can finish
before a `follow`, `wait` or `send`. Even without `send.wait`, an `inspect`
can return while `send` is waiting for the PTY write.

The Params and Result columns summarize the schemas returned by `describe`.
The Errors column lists the codes advertised by `describe`. The server can
also reject a request before dispatch or substitute an error for a large
reply. See [known omissions](spec/coverage/connection.md).

<!-- generated: methods -->
| Method      | Class    | Access   | Params                                                            | Result                                                            | Errors |
| ----------- | -------- | -------- | ----------------------------------------------------------------- | ----------------------------------------------------------------- | ------ |
| `run`       | mutation | control  | `argv, cwd?, env?, interactive?`                                  | `{session, log}`                                                  | `invalid_request`, `limit_exceeded`, `internal`, `read_only` |
| `follow`    | read     | control  | `session, after, timeout_ms?, max_bytes?`                         | `{exit?, data, start_offset, next_offset, incomplete?, unsaved?}` | `invalid_request`, `no_such_session`, `cancelled`, `internal`, `read_only` |
| `stop`      | mutation | control  | `session`                                                         | `{}`                                                              | `invalid_request`, `no_such_session`, `read_only` |
| `create`    | mutation | control  | `label?, argv?, cwd?, env?, cols?, rows?, on_exit?, size_policy?` | Session                                                           | `invalid_request`, `limit_exceeded`, `internal`, `read_only` |
| `list`      | read     | watch    | `after?`                                                          | Page                                                              | `invalid_request` |
| `inspect`   | read     | watch    | `session`                                                         | Session                                                           | `invalid_request`, `no_such_session` |
| `end`       | mutation | control  | `session`                                                         | `{}`                                                              | `invalid_request`, `no_such_session`, `not_running`, `signal_failed`, `read_only` |
| `signal`    | mutation | control  | `session, signal`                                                 | `{}`                                                              | `invalid_request`, `no_such_session`, `not_running`, `signal_failed`, `read_only` |
| `remove`    | mutation | control  | `session`                                                         | `{}`                                                              | `invalid_request`, `no_such_session`, `running`, `internal`, `read_only` |
| `label`     | mutation | control  | `session, label`                                                  | Session                                                           | `invalid_request`, `no_such_session`, `limit_exceeded`, `internal`, `read_only` |
| `resize`    | mutation | control  | `session, cols?, rows?, policy?`                                  | `{}`                                                              | `invalid_request`, `no_such_session`, `not_running`, `read_only` |
| `read`      | read     | watch    | `session, scrollback?, format?, scope?`                           | Read                                                              | `invalid_request`, `no_such_session`, `scope_unavailable`, `internal` |
| `tail`      | read     | watch    | `session, after, max_bytes?`                                      | Tail                                                              | `invalid_request`, `no_such_session`, `internal`, `limit_exceeded` |
| `record`    | read     | control  | `session, after, max_bytes?`                                      | Recorded                                                          | `invalid_request`, `no_such_session`, `internal`, `read_only` |
| `send`      | mutation | interact | `session, text?, keys?, data?, paste?, wait?`                     | Sent                                                              | `invalid_request`, `no_such_session`, `not_running`, `input_overflow`, `cancelled`, `internal`, `limit_exceeded`, `read_only` |
| `wait`      | read     | control  | `session, until, after?, timeout_ms?`                             | Waited                                                            | `invalid_request`, `no_such_session`, `not_running`, `cancelled`, `limit_exceeded`, `read_only` |
| `cancel`    | mutation | control  | `id`                                                              | `{cancelled}`                                                     | `invalid_request`, `read_only` |
| `detach`    | mutation | control  | `session, channel, reason?`                                       | `{}`                                                              | `invalid_request`, `no_such_session`, `no_such_attachment`, `limit_exceeded`, `read_only` |
| `subscribe` | stream   | watch    | `after?, incarnation?`                                            | Subscribed                                                        | `invalid_request` |
| `ack`       | mutation | control  | `session, record_ids?`                                            | `{record_ids}`                                                    | `invalid_request`, `no_such_session`, `internal`, `read_only` |
| `describe`  | read     | watch    | `method?`                                                         | Description \| Catalog                                            | `invalid_request` |
<!-- end generated -->

- `run` requires `serve --log-dir DIR`. Pass an argument vector, not a shell
  string. It returns `{session, log}`: a fresh UUID and the output path on
  the host. `cwd` and `env` work as for `create`. With no `interactive` flag,
  the server adds no terminal-specific environment variables and the command
  sees EOF on stdin. The server reads stdout and stderr
  from one pipe into the log. The command has no screen, does not appear
  in `list` or session events and cannot be opened. With `interactive: true` it gets a new PTY with the
  defaults of `create`. Use that same UUID for `OPEN`, `send` and `read`.
  Neither kind of command saves a screen on disk.
- `follow` waits up to `timeout_ms` (0 by default, at most 300000) for a
  command to finish. It returns the newest `max_bytes` (1–65536, default
  65536) after byte offset `after` as base64 `data`. Offsets count raw bytes
  before encoding, including terminal escapes. A `start_offset` above
  `after` marks skipped output. Each reader passes its own `next_offset` as
  the next `after`. A missing or damaged log may yield `incomplete: true`
  even with a known `exit`. If the server cannot save the exit record,
  it returns `unsaved: true` and keeps the result in memory until restart.
  A completed command remains readable after terminal removal and server
  restart while its log and exit record exist.
  Without a live command or a recorded exit, `no_such_session` means
  the outcome is unknown. Check the log path returned by `run` for any
  surviving bytes. Cancelling a follow never stops the command.
- `stop` requests SIGTERM for the command's process groups. After five
  seconds the server escalates to SIGKILL. Normal exit also cleans up
  remaining groups in the same POSIX session, including background
  jobs. A process that starts its own session leaves this boundary. After
  cleanup, the output reader starts a 500 ms timer when it notices the
  leader has exited. It checks the timer when waiting for more output,
  not during a log write. If the timer wins, it stops reading and reports
  `incomplete: true`. Only `follow` returning an `exit` confirms completion.
  The server does not automatically expire command logs.
- `create`: `argv` defaults to the user's login shell, `cwd` to the server
  user's home directory, `cols` to 80, `rows` to 24, `on_exit` to `remove`,
  `size_policy` to `latest`.
  `env` adds to or overrides the server's environment. With `--preserve-env`,
  the server ignores overrides of inherited names. For a PTY the server
  sets `TERM` to `xterm-ghostty` unless the client's `TERM` override was
  accepted. Two values always come from the server: `CLANKERMUX_SESSION`
  is the new session's id and `CLANKERMUX_SOCKET` is the absolute path
  of the server's Unix socket. A client inside the terminal uses them to
  find its session and server. The child runs in a new session with the
  PTY as its controlling terminal.
- `end` sends SIGHUP to the session's processes. `signal` sends the named
  signal (`HUP`, `INT`, `TERM`, `KILL`, ...) to them. The targets are the
  child's process group while it exists, and otherwise every process that
  holds the PTY slave open. Both reply at once; the exit arrives as an
  event. Both fail with `not_running` unless `status` is `running`, and
  with `signal_failed` when no target could be signalled.
- `remove` deletes a session whose `status` is `exited` or `restored`,
  including its park files but not logs or exit records. Fails with
  `running` otherwise. The reply does not wait for attachment grace.
  Without unfinished attachments, removal waits for the server to number
  any exit still being published. Open attachments get `CLOSED removed`.
- `resize` sets the size policy, `latest`, `smallest` or `fixed`, then
  applies the size as a report at once, without coalescing, under every
  policy (see Size). A side left out keeps the session's, and so does
  `policy`; one of `cols`, `rows` and `policy` is required. Fails with
  `not_running` unless `status` is `running`.
- `list` returns a Page: `{sessions: Session[], next?}`. Sessions are
  ordered by `id`; at most `limits.page` per reply; `next` is the last id
  when more remain, to pass as `after`. Sessions carry no program status
  records, only their `attention`; use `inspect` once per session for the
  records.
- `read`: the session's terminal through the engine's formatter. `format`
  is `text` (the default), `vt` or `html`; `scope` is `screen` (the
  default), `history`, `alternate` or `last_command`:
  - `screen`: the last `scrollback` lines of history (a line count,
    default 0) followed by the screen. `scrollback` is refused with any
    other scope.
  - `history`: all the history the terminal keeps, then the screen.
  - `alternate`: the alternate screen, when it is the active one; on the
    primary screen this fails with `scope_unavailable`. `screen` and
    `history` read the active screen, so on the alternate screen they
    read it too (it has no history), and the primary screen's history
    cannot be read until the program leaves it.
  - `last_command`: the output of `Session.command` (see Commands): the
    stream from its `output` offset to its `end`, or
    to now while it runs, fed to a new terminal of the session's size
    and formatted. A program that moves the cursor beyond its own output
    or resizes meanwhile renders differently than it did. With no such
    command, which is what a session without shell integration shows,
    it fails with `scope_unavailable`. Bytes the stream no longer holds,
    and all of them for a session loaded from a park file, are left out
    and `truncated` is set.

  Lines are logical: soft-wrapped rows joined, trailing blanks trimmed.
  `text` puts a newline after each line. `vt` is the formatter's
  control-sequence output: SGR styles and OSC 8 hyperlinks, lines
  separated by CR LF, no modes or cursor. `html` is the formatter's HTML: one
  `<div>` with inline styles, newlines inside it, palette colours as the
  CSS variables `--vt-palette-0` to `--vt-palette-255`, which the page
  defines. The oldest lines are dropped to keep the reply under
  `limits.max_frame`, and `truncated` is set: for `text` whole lines
  (the newest characters of a single line too long to fit), for `vt` and
  `html` the formatting starts at a later row. If no row fits, `vt` and
  `html` can return an empty string with `truncated: true`. In that case
  there is no `<div>`. All statuses support these formats. For restored
  sessions, the formatter reads the terminal from the saved snapshot.
- `tail`: the stream as plain text from the offset `after`, from the
  bytes the server retains (see Stream, offsets and markers). When they
  no longer reach back to `after`, the text starts at the oldest byte
  retained and `truncated` is set; `after` past the current offset is
  `invalid_request`. The reply covers the stream from `start_offset` to
  `next_offset`, which a client passes as the next `after`; `complete`
  says there is nothing more to read now: `next_offset` is the current
  offset, or the rest is pending. On `complete: false`, ask again. If only
  unfinished data remains, the next page can be empty with `complete: true`
  and the same `next_offset`.
  The page ends at the first boundary outside a sequence or character
  at or past `max_bytes` stream bytes (default 65536, at least 1) where
  the next call can resume without changing the text. At a truncated
  start the filter finishes skipping the cut line.

  For CR and LF, a text byte is any byte outside escape sequences,
  even a control the filter later drops, or a CR, LF or TAB executed
  inside CSI. Keep a CR that produces a line break pending until the
  next text byte or stream end. If that byte is LF, consume it with
  the CR, even across intervening sequences or the page limit. A live
  progress update ending in CR returns the text before the CR at once;
  its line break waits for the next update or exit.
  An unfinished sequence or character also stays pending until it
  finishes or the stream ends.

  A page may end sooner to fit `limits.max_frame`. If the first
  indivisible sequence or group cannot fit, return `limit_exceeded`.
  Works for every status: an exited session keeps its stream until removal;
  a session loaded from a park file has none, so `text` is empty and
  `start_offset` and `next_offset` are its `offset`. The filter:
  - decode UTF-8. A lead byte (0xC2 to 0xF4) groups with as many following
    continuation bytes as its width allows. Emit one U+FFFD per invalid
    group, including a group interrupted or left short at stream end.
    A stray invalid byte forms its own group;
  - at a `truncated` start, the bytes before the first LF or ESC are
    skipped: the rest of a line, a character or a sequence's payload
    cut by the ring;
  - removed: escape sequences, which are ESC followed by intermediates
    (0x20 to 0x2F) and a final byte (0x30 to 0x7E); CSI (`ESC [`) up to
    its final byte (0x40 to 0x7E), where LF, CR and TAB are carried out,
    ESC starts a new sequence, other C0 controls are dropped, and any other
    byte ends it and is dropped. CAN and SUB end any of these sequences;
  - skip OSC, DCS, SOS, PM and APC (`ESC ]`, `P`, `X`, `^`, `_`) through
    BEL, ST (`ESC \`), CAN or SUB. Any other ESC ends the string and starts
    a new escape sequence. Unlike the screen, the filter treats BEL as a
    terminator even for DCS, SOS, PM and APC and never treats a raw 0x9C
    as a terminator;
  - removed: C0 controls but LF, CR and TAB, DEL, and C1 controls
    (U+0080 to U+009F);
  - CR becomes LF. Drop an LF if the previous text byte was CR.
    So CR LF (with `ESC [ K` between them or not) is one newline,
    but CR BEL LF is two. A retained CR immediately before `start_offset`
    suppresses a leading LF, but not an LF after a leading escape sequence.
    A progress line redrawn after CR is a line each time; TAB is kept.
- `record` returns a completed session's exit and final stream offset,
  even after removal, while the server retains its log. The `tail` field
  covers the newest `max_bytes` stream bytes after `after` (1 to 65536,
  default 65536). It sets `truncated` when this limit moves `start_offset`
  past `after`. It filters the bytes as a `tail` starting at `start_offset`,
  keeping any partial first line. Without a completion marker the server
  returns `no_such_session`. If a marker exists but lacks a final offset,
  the log is missing or its length differs from the offset, the server
  returns `internal` and no output. A small configured `max_frame` can
  also cause `internal` if the filtered window exceeds the reply budget.
  Retry with a smaller `max_bytes`.
- `send` takes exactly one of `text` (UTF-8, written as typed), `keys`
  (key names, see Keys) and `data` (base64 bytes). With `paste: true`,
  `text` or `data` is encoded as the engine encodes a paste: control
  bytes that could end it or run a command (ESC, NUL, DEL, ...) become
  spaces, and the whole is bracketed (`ESC [200~` ... `ESC [201~`) when
  the session's terminal has mode 2004 set, else its newlines become
  carriage returns. The bytes are written to the PTY as one unit. The
  reply, Sent, comes once they are written; its `at` is the session's
  cursor when the bytes were queued. Use it as `after` to search retained
  output from that point. With `wait` (`{until, timeout_ms?}`), the server
  arms the wait at that cursor before queuing the bytes and includes its
  result in the reply. The same retention limits apply. Its `status` counts only
  records set after it was armed, not one already in a state. The
  terminal's echo of what was typed is output too: match on what only
  the program prints. Fails with `not_running` unless the session is
  running and its PTY is open, and
  with `invalid_request`, writing nothing, for an unknown key (named in
  the message), `keys` with `paste`, or an invalid `wait`. Cancelling a
  `send` stops its wait, not its bytes.
- `wait` answers when one of the facts in `until` holds at or after the
  cursor `after` (`{offset, marker}`, default the session's cursor when
  the request is handled; not past it, else `invalid_request`). A fact
  that already holds there answers at once. `until` names one or more:
  - `exited: true`: the stream has ended (`restored`: at once, without
    `exit`);
  - `output: {text}` or `output: {regex}` (Rust `regex` syntax, on
    bytes): the stream from `after` on, as plain text: printable
    characters, newlines and tabs, with escape sequences, carriage
    returns and other controls left out, searched from `after.offset` or
    the oldest retained byte when that is gone. If the stream drops bytes
    before the waiter scans them, the search restarts at the oldest retained
    byte. It cannot match across the gap or recover a match in lost output.
    As with an `after` inside an escape sequence, the search treats the
    remaining part of that sequence as text. Text more than 256 KiB
    behind the newest may be dropped from the search, and a `regex` match
    is found when it starts at most 64 KiB before the output that
    completes it. On an empty plain-text stream a zero-width match
    points to the scanned offset. If the encoded reply exceeds
    `max_frame`, `wait` and `send` with `wait` return `limit_exceeded`.
    Input already queued by `send` remains queued;
  - `status: {states, record?}`: a program status record, or the record
    with id `record`, is in one of `states` (`idle`, `working`, `done`,
    `blocked`, `error`);
  - `prompt: true`: a primary prompt start reported by the terminal engine
    after `after.offset`, including a redraw. Right, continuation and secondary
    prompts do not count. See [Commands](#commands) for the markers;
  - `quiet_ms: n`: no output for `n` ms, counted from the later of the
    request and the last output.

  When several hold at once, the first of `output`, `prompt`, `status`,
  `exited` and `quiet_ms` wins. Each check tests these facts against the
  same output. A timeout never advances the cursor past output still
  waiting to be searched. A zero timeout checks once. If a positive
  timeout expires during a search and that check finds no fact, the
  server checks once more. Output visible at that final check can match
  even if it arrived after the deadline. This also applies to `send.wait`.

  After the stream ends, the program can no longer report status. For the
  remaining records, `ack` can still set `seen` on a `done` or `error` record.
  No other field of the record changes, and the mark does not count as
  a new report. A wait for `status` alone that finds no match after exit
  cleanup stays pending until timeout, cancellation or session removal.
  `timeout_ms` (none: no limit) ends the wait with reason `timeout`, a
  result, not an error. Fails with `no_such_session`, also when the
  session is removed while waiting, and with `not_running` when the
  stream has ended (or the session is `restored`) and nothing matched for
  a wait on `output`, `prompt` or `quiet_ms`.
- `cancel` ends the pending `wait`, `send` with a wait, or `follow` identified
  by request `id` on this connection: it gets `ERROR cancelled`, and then the
  `cancel` replies `{cancelled: true}`. After that reply the cancelled
  request sends nothing more. An `id` that is not pending replies
  `{cancelled: false}`.
- `detach` ends the attachment whose `channel` (see AttachmentInfo) is
  given, with `CLOSED {reason: "detached", message}`, `message` being
  `reason` when given, at most `limits.text` bytes, else
  `limit_exceeded`. Any connection may detach any attachment, of a
  session of any status. Replies at once; the attachment's `CLOSED`
  follows its pending frames on its own connection. Fails with
  `no_such_attachment` when the session has no open attachment with
  that `channel`.
- `subscribe` starts `EVENT` frames on this connection. Its reply,
  Subscribed, has `oldest`, the `seq` of the oldest event the server
  retains (`latest + 1` when it retains none), and `latest`, the `seq`
  of the latest event (0 before the first). With `{}` as `params` the
  reply also holds the first page of current sessions, as `sessions` and
  `next?` of a Page. Only events numbered after `latest` follow it. The
  page can already show their effects. Later pages come from `list`.
  With `after` and `incarnation`, required together, the reply holds
  `gap` instead. The retained events with `seq` above `after` follow it
  in order before any later event. `after` is the `seq` of the last event the
  client applied, or `latest` of a reply; `incarnation` the `WELCOME`'s
  it was counted in. `gap` is true when `incarnation` is not the
  server's (`seq` counts from 1 again on every start) or when events
  after `after` are no longer retained (`after + 1 < oldest`); then no
  event is replayed, later ones follow as usual, and the client pages
  `list` again for the current state. An `after` above
  `latest` with the server's `incarnation` is `invalid_request`. A
  connection subscribes once: a later `subscribe` with `{}` returns
  Subscribed with the first page and changes nothing, one with `after`
  is `invalid_request`.
- `describe` answers the catalog of the protocol this server speaks:
  each method with its class, minimum proxy `access` (see [Trusted proxy](#trusted-proxy)),
  the JSON Schemas (2020-12) of its `params`
  and `result`, the codes its `ERROR` can carry and examples, then the
  events, the frames and the error codes. A schema refers to the shared
  definitions as `#/$defs/NAME`, `$defs` being a field of the reply, so a
  validator takes the schema with the reply's `$defs` beside it. Params
  schemas set `additionalProperties: false` on every object with fixed
  fields, as the server refuses undefined fields; result and event
  schemas leave it unset, as a client ignores fields it does not know.
  An optional field is absent, never `null`. A schema holds the bounds
  of a single field (`minimum`, `minLength`, `minItems`) and constraints
  across fields, such as `send`'s one payload and `wait`'s requirement for
  at least one condition. With `method`, the reply is a Description:
  that method and the definitions it refers to; a name that is not a
  method is `invalid_request`. A class is `read` (answers from the
  server's state and changes nothing), `mutation` or `stream` (starts
  frames that follow the reply).
- `ack` marks `done` and `error` records of the session seen: those
  named by `record_ids`, every one when it is absent. The reply lists the
  records it marked; ids that name no such record, or one already seen,
  are left out. Each marked record gets `program_status_changed` with
  `reason: ack`. Works for every status; the marks are saved as described
  under Persisted state.

Sent

<!-- generated: type Sent -->
| Field  | Type             | Meaning |
| ------ | ---------------- | ------- |
| `at`   | {offset, marker} | The session's cursor when the bytes were queued. |
| `wait` | Waited?          | With `send.wait`: its result. |
<!-- end generated -->

Waited

Use `at` as `after` for another search, not as `OPEN.resume`. After marker
eviction, `at.marker` can count resizes that happened after the match.

<!-- generated: type Waited -->
| Field    | Type                                                                  | Meaning |
| -------- | --------------------------------------------------------------------- | ------- |
| `reason` | `exited` \| `matched` \| `status` \| `prompt` \| `quiet` \| `timeout` | |
| `at`     | {offset, marker}                                                      | Just past the match, after the output holding the prompt, or at stream end for exit. For status, quiet and timeout, the cursor of the check that decided the result. |
| `exit`   | ({code} \| {signal})?                                                 | `exited`: the session's `exit`. |
| `match`  | {text, offset}?                                                       | `matched`: the plain text that matched and the stream offset of its first byte. |
| `record` | StatusRecord?                                                         | `status`: the record, as `inspect` shows it. |
<!-- end generated -->

Keys

Join modifiers (`ctrl`, `shift`, `alt`, `super`, each at most once, in any
order) and the key with `+`. The key is `enter`, `tab`, `esc`, `backspace`,
`space`, `up`, `down`, `left`, `right`, `home`, `end`, `pageup`, `pagedown`,
`insert`, `delete`, `f1` to `f12`, or one non-control Unicode scalar.
Names ignore ASCII case. Single characters keep their case: `A` means
`shift+a`. Likewise `?` means `shift+/`. Use `+` for plus, `ctrl++` for
Control plus. A bare `ctrl+` has no key.

The [Lean rule](spec/V2/SendKeys.lean) models how the server reads keys.
The current parser also accepts leading zeros, as in `f01` for `f1`.

The engine encodes each press on a US layout using the program's current
modes (cursor and keypad application modes, kitty keyboard flags,
modifyOtherKeys). For example, `up` is `ESC [A` or `ESC O A` as the program
asked. The server encodes all keys in a request against the modes when
it handles the request and writes them as one unit.

Read

<!-- generated: type Read -->
| Field       | Type                                | Meaning |
| ----------- | ----------------------------------- | ------- |
| `text`      | string                              | |
| `cols`      | int                                 | |
| `rows`      | int                                 | |
| `cursor`    | {x, y}?                             | Zero-based; absent for a session loaded from a park file. |
| `offset`    | int                                 | Stream offset at the time of the read. |
| `status`    | `running` \| `exited` \| `restored` | |
| `truncated` | bool?                               | Present and true when lines were left out: cut to fit `max_frame`, or, for `last_command`, bytes the stream no longer holds. |
<!-- end generated -->

Recorded

<!-- generated: type Recorded -->
| Field    | Type               | Meaning |
| -------- | ------------------ | ------- |
| `exit`   | {code} \| {signal} | |
| `offset` | int                | The final stream offset. |
| `tail`   | Tail               | The newest output after the requested offset, filtered as for `tail`. |
<!-- end generated -->

Tail

<!-- generated: type Tail -->
| Field          | Type   | Meaning |
| -------------- | ------ | ------- |
| `text`         | string | Plain text: the stream without escape sequences, and without controls but LF, CR and TAB; see `tail`. |
| `start_offset` | int    | Where the text starts: `after`, or later when truncated. |
| `next_offset`  | int    | Where it ends; the next `after`. |
| `complete`     | bool   | Nothing more to read now: `next_offset` is the current stream offset, or what follows it is unfinished. |
| `truncated`    | bool?  | Present and true when `start_offset` is above `after`. |
<!-- end generated -->

Catalog

<!-- generated: type Catalog -->
| Field      | Type                                                          | Meaning |
| ---------- | ------------------------------------------------------------- | ------- |
| `protocol` | int                                                           | The protocol version, as in `WELCOME`. |
| `version`  | string                                                        | The server's release. |
| `methods`  | MethodInfo[]                                                  | |
| `events`   | {name, summary, schema, examples}[]                           | |
| `frames`   | {name, type, direction, channel, payload, summary, schema?}[] | |
| `errors`   | {code, summary}[]                                             | |
| `$defs`    | object                                                        | The schemas the others refer to, as `#/$defs/NAME`. |
<!-- end generated -->

Description

<!-- generated: type Description -->
| Field      | Type       | Meaning |
| ---------- | ---------- | ------- |
| `protocol` | int        | The protocol version, as in `WELCOME`. |
| `version`  | string     | The server's release. |
| `method`   | MethodInfo | |
| `$defs`    | object     | The schemas `method` refers to, as `#/$defs/NAME`. |
<!-- end generated -->

MethodInfo

<!-- generated: type MethodInfo -->
| Field      | Type                               | Meaning |
| ---------- | ---------------------------------- | ------- |
| `name`     | string                             | |
| `class`    | `read` \| `mutation` \| `stream`   | |
| `access`   | `watch` \| `interact` \| `control` | |
| `summary`  | string                             | |
| `params`   | any                                | JSON Schema of `params`; objects refuse undefined fields. |
| `result`   | any                                | JSON Schema of `REPLY.result`; objects may gain fields. |
| `errors`   | ErrorCode[]                        | The codes its `ERROR` can carry. |
| `examples` | {params, result}[]                 | |
<!-- end generated -->

### Session

<!-- generated: type Session -->
| Field            | Type                                | Meaning |
| ---------------- | ----------------------------------- | ------- |
| `id`             | string                              | UUID assigned by the server, never reused. |
| `label`          | string                              | At most `limits.label` bytes. |
| `status`         | `running` \| `exited` \| `restored` | |
| `argv`           | string[]                            | |
| `cwd`            | string                              | Working directory at creation. |
| `pid`            | int?                                | While the child is alive. |
| `cols`           | int                                 | Current size. |
| `rows`           | int                                 | Current size. |
| `title`          | string                              | From the program, OSC 0 or 2. |
| `pwd`            | string                              | From the program, OSC 7; the path only, host dropped, percent-decoded. |
| `on_exit`        | `remove` \| `keep`                  | |
| `created_at`     | string                              | RFC 3339. |
| `exited_at`      | string?                             | RFC 3339. |
| `exit`           | ({code} \| {signal})?               | `signal` by name. |
| `offset`         | int                                 | Current stream offset. |
| `marker`         | int                                 | Sequence number of the latest marker, 0 if none. |
| `attachments`    | AttachmentInfo[]                    | Open attachments, in the order they opened. |
| `command`        | {start, output?, end?, exit?}?      | The command running or the last that ran; see Commands. |
| `program_status` | StatusRecord[]?                     | Only in `inspect`; see Program status. |
| `attention`      | {state, kind?, app?, msg?, record}? | The record that most wants the user; see Program status. |
| `size`           | {policy, owner?}                    | The size policy, and under `latest` the `channel` of the attachment whose report is current; see Size. |
<!-- end generated -->

AttachmentInfo

<!-- generated: type AttachmentInfo -->
| Field        | Type            | Meaning |
| ------------ | --------------- | ------- |
| `channel`    | int             | Assigned by the server at `OPEN`, unique on it and never reused while it runs; not the frame channel, which only its connection knows. `detach` takes it. |
| `client`     | {name, version} | From the connection's `HELLO.client`, each cut to 32 bytes with control characters replaced by `?`. |
| `read_only`  | bool            | |
| `viewport`   | {cols, rows}?   | Its latest accepted viewport report, in `OPEN` or `VIEWPORT`. |
| `since`      | string          | When it opened, RFC 3339. |
| `last_input` | string?         | When it last sent `INPUT` the server accepted, RFC 3339. |
<!-- end generated -->

`restored` means the session was running when a previous server
incarnation stopped. It has a screen but no process and no exit.

In `exit`, an unlisted signal is its decimal number as a string. If the
server cannot obtain the child's exit status, it reports `code: -1`.

`create` refuses a `cwd` longer than `limits.text` bytes. `argv` as a
whole is bounded by `limits.control_body`. The server truncates `title`
and `pwd` to `limits.text` bytes each. Saved fields such as `label` can
exceed a limit [lowered on restart](#persisted-state).

### Events

`EVENT` is `{seq, event, ...}`. `seq` numbers the events of a server
incarnation from 1, across sessions, in the order every subscriber gets
them. The server retains the latest `limits.events` events in memory for
`subscribe {after}`, fewer when they would exceed twice
`limits.max_frame` bytes as frames.

<!-- generated: events -->
| Event                    | Fields                           | When |
| ------------------------ | -------------------------------- | ---- |
| `session_created`        | `session`                        | A session was created. |
| `session_changed`        | `session`                        | Label, `cols`/`rows`, `size` (policy or owner), title, pwd, `attachments`, `attention` or `command` changed; not `last_input` alone. |
| `session_exited`         | `session`                        | The stream ended; `exit` is set. |
| `session_removed`        | `id`                             | Removed by request, or by `on_exit: remove`. |
| `program_status_changed` | `id, record, reason`             | One record was set; see Program status. |
| `program_status_removed` | `id, record_ids, reason`         | Records were dropped or cleared. |
| `bell`                   | `id`                             | BEL, at most one per session per 100 ms. |
| `notification`           | `id, title, body`                | OSC 9 or OSC 777 `notify`; `title` empty when the sequence has none. |
| `progress`               | `id, state, progress?`           | OSC 9;4. |
| `command_started`        | `id, offset`                     | OSC 133 `C`: the command's output starts. |
| `command_ended`          | `id, offset, exit?`              | OSC 133 `D`, with the exit code the shell sent. |
| `attachment_opened`      | `id, channel, client, read_only` | An `OPEN` attached. |
| `attachment_closed`      | `id, channel, reason`            | The attachment ended. |
<!-- end generated -->

Start with `subscribe {}`. Apply its page, subsequent `list` pages and
numbered events in wire order on that connection. For each session in
one server incarnation, the summaries in those pages and in
`session_created`, `session_changed` and `session_exited` never go back
to an older state.

To continue after a disconnect, resume from the last applied cursor
**before** applying new `list` pages. The same order holds if there is
no gap. A `list` reply alone does not advance the cursor. Replaying from
an earlier cursor or mixing replies from different connections can show
older state.

Overlapping changes can skip an intermediate state or repeat a newer one.
For example, if two renames overlap, both events can show the second label.
The first label can reappear after the second only if it was set again.
A `session_changed` can already show `exited` before `session_exited`.

This order does not give a snapshot across sessions. It does not cover
`ATTACHED`, other request replies or events without a session summary.
For example, a program status event still reports the record that changed,
even if a page already shows the effect of a later acknowledgement.

`id` is the session id in every event that carries it. For a terminal
started in this server incarnation, the server numbers exactly one
`session_exited`, with the exit result and final stream offset and marker,
before `session_removed`, even if a client removes the
session as soon as `wait` reports its exit. The events need not be
adjacent. A subscriber joining late or resuming after a gap may miss
the exit. A terminal loaded at startup (`exited` or `restored`) can be
removed without another exit event.

After `session_removed`, the server numbers no further `session_created`,
`session_changed` or `session_exited` for that id in this incarnation,
even if a viewport report was pending when the session was removed.

- `notification`: `title` and `body` are at most `limits.text` bytes each,
  truncated, and are untrusted text from the program. OSC 99 (kitty) is
  not reported: the engine does not parse it.
- `progress`: `state` is `remove`, `set`, `error`, `indeterminate` or
  `pause`, as the program sent it; `progress` is 0 to 100 when it sent
  one. A full reset (RIS) sends `progress {state: remove}`.
- `command_started` and `command_ended`: `offset` is the stream offset
  just after the sequence's terminator (BEL or ST, also when an ST is
  split across two reads of the PTY), the same as in `Session.command`.
- `attachment_opened`: `channel` and `client` are as in the session's
  `attachments` (see AttachmentInfo): the server's own number for the
  attachment, which `detach` takes, not the frame channel.
- `attachment_closed`: `reason` is the `CLOSED` reason (`closed`,
  `removed`, `stopping`, `detached`) when the attachment got one, the error code when
  an `ERROR` ended it, and `disconnected` when its connection closed.
  For a removed session it may follow `session_removed`.

### Program status

The server installs the engine's program-status effect, keeps one OSC 7501
record per record id, and drops `working` and `blocked` records when the
stream ends, at any prompt start (not just primary prompts), and when a
session is loaded from a park file. The root record has the id `""`.
Records hold exactly the keys of their last report; `inspect` resolves `app` from the nearest ancestor present at that
moment, as the protocol describes. Live sessions keep at most
`limits.records` records each, evicting the least recently updated first.

<!-- generated: type StatusRecord -->
| Field        | Type                                                  | Meaning |
| ------------ | ----------------------------------------------------- | ------- |
| `id`         | string                                                | The record id; `""` for the root. |
| `state`      | `idle` \| `working` \| `done` \| `blocked` \| `error` | |
| `kind`       | string?                                               | |
| `app`        | string?                                               | In `inspect`, resolved from the nearest ancestor when the record has none. |
| `title`      | string?                                               | |
| `msg`        | string?                                               | |
| `progress`   | int?                                                  | 0 to 100. |
| `updated_at` | string                                                | RFC 3339. |
| `seen`       | bool?                                                 | On `done` and `error` records only: false until `ack`. |
<!-- end generated -->

`seen` is on `done` and `error` records only: false when reported, true
once `ack` marked it. A new report on the id replaces the record, so it is
unseen again. Records keep `seen` through a park and a load.

`reason` in `program_status_changed` is `report` (the program reported
the record) or `ack`. In `program_status_removed` it is `clear` (a
`clear` report, or a full reset), `prompt` (a prompt start), `exit` (the
stream ended), `restore` (loaded from a park file, at the start of a
server, so only a `subscribe {after}` of the new incarnation sees it) or
`evicted` (over `limits.records`).

`attention` is the most urgent record that wants the user, absent when
none does: a `blocked` record, then an unseen `error`, then an unseen
`done`, then `working`; `idle` and seen records never count. Among
records of one state the shallowest id wins (the root first), then the
latest report. It is `{state, kind?, app?, msg?, record}`, `record` the
record's id and `app` resolved as `inspect` resolves it. It is in every
Session, and `session_changed` is sent when it changes, except at the end
of the stream, when `session_exited` carries it.

### Commands

The server installs the engine's semantic-prompt effect and keeps each
command a shell marks with OSC 133 as a range of stream offsets. A
mark's offset is the one just past its own sequence, as in the
`command_started` and `command_ended` events (for a sequence ended by
ESC and a byte other than `\`, the engine acts at the ESC and the offset
may lie further on).

The engine interprets OSC 133 `A`, `P` and `N` as prompt starts.
`k=r`, `k=c` and `k=s` mean right, continuation and secondary. The
default, including `k=i` or an unknown kind, is primary. OSC 9;12 also
reports a primary prompt.

- A primary prompt starts a command at `start`. If the newest command is a
  prompt still waiting (no `output`, no `end`), a redraw changes nothing;
  when the newest ended without output (an empty command line), the new
  prompt replaces it.
- `C` (output start) sets `output` on a waiting prompt, or starts a
  command with `start` and `output` there.
- `D` (command end) sets `end`, and `exit` when the shell reports it, on
  the newest command unless it has ended.
- `B` and non-primary prompts do not change command ranges.

Live sessions keep at most `limits.commands` commands, dropping the
oldest first. Commands persist in the park file. `Session.command` is
the newest command with `output`: the command running, or the last that
ran, with its `exit`, also while the shell waits at the next prompt.
A change of it sends `session_changed`, once for all the marks in one
read of the PTY. A session whose shell
has no integration has no `command`.

## Attach

### Stream, offsets and markers

Each session has one stream: the PTY output bytes, plus markers. The offset
of a byte is its position in the stream, from 0 at creation. Markers are
`RESIZED` and `EXITED`. Each marker has a sequence number `seq`, from 1,
increasing per session, and the offset at which it happened. The server
retains at least the last `limits.ring` bytes of the stream and the last
`limits.markers` markers whose offsets lie within them.

Every client of a session receives the same bytes. No byte is filtered or
rewritten per client. A cursor is `{offset, marker}`: the next byte to
receive and the latest marker already reflected. A stream served from a
cursor sends the bytes from `offset` and the markers with `seq` greater
than `marker`, each marker before any byte at or past its offset.

For `create`, the stream ends after PTY EOF and the child is reaped.
For interactive `run`, the server can also end the stream after the
500 ms drain deadline described under `stop`. No output follows `EXITED`.
`exit` is the reaped child's status. For `create`, if the child exits but a
descendant keeps the PTY open, the session stays `running` without a `pid`.
Closing the PTY descriptors does not end the session while the child
is still running. Once the server observes PTY EOF,
`INPUT` and `send` fail with `not_running`. A `send` already blocked on
the closed PTY fails with `internal`. Viewports still update the display.

### OPEN

<!-- generated: type Open -->
| Field       | Type                                     | Meaning |
| ----------- | ---------------------------------------- | ------- |
| `session`   | string                                   | The session's id. |
| `read_only` | bool?                                    | Default false. |
| `viewport`  | {cols, rows, cell_width?, cell_height?}? | |
| `profile`   | {fg?, bg?, cursor?, scheme?}?            | Colours as `#rrggbb`; `scheme` is `light` or `dark`. |
| `resume`    | {incarnation, offset, marker}?           | |
<!-- end generated -->

Checks, in order, each failing with `ERROR` on the channel:

1. the channel is not in use, else `channel_in_use`;
2. on a session-scoped connection, `session` matches the scope, else
   `invalid_request` without looking up the session;
3. the session exists, else `no_such_session`;
4. the client sent an `engine` in `HELLO` equal to the server's, else
   `engine_mismatch`;
5. the session has fewer than `limits.attachments` open attachments, else
   `limit_exceeded`.

The attachment then joins the session's `attachments`. A writable `OPEN`
with `viewport` on a running session is a viewport report applied at once
(see Size), before the snapshot is taken, bypassing coalescing; a
`profile` without `viewport` sets the profile alone. On any other session
both are ignored. A `cols` or `rows` of 0, in `OPEN` or
`VIEWPORT`, is `invalid_request`. For `OPEN`, the server checks the
viewport after the channel and scope checks but before the session lookup.

### ATTACHED

<!-- generated: type Attached -->
| Field            | Type    | Meaning |
| ---------------- | ------- | ------- |
| `offset`         | int     | Cursor offset the attachment continues from. |
| `marker`         | int     | Cursor marker: latest `seq` reflected in the snapshot, or in the client's terminal when resuming. |
| `cols`           | int     | |
| `rows`           | int     | |
| `session`        | Session | |
| `snapshot_bytes` | int?    | Present when a snapshot follows, absent when the attachment resumes: the total length of the snapshot (the sum of the `SNAPSHOT` payloads, possibly 0), so a client can size its buffer. |
<!-- end generated -->

Send `resume` only for the cursor your terminal has applied, including
its markers. If you no longer have that terminal state, omit `resume`.

The attachment resumes when `OPEN.resume.incarnation` equals the server's
incarnation, `OPEN.resume.offset` lies within the retained stream, and
every marker with `seq` above `OPEN.resume.marker` is retained. Otherwise
a snapshot follows. A client tells them apart by `snapshot_bytes`: present
(even 0) for a snapshot, absent for a resume. Under the server's incarnation, a `marker` above the session's
latest `seq` fails with `invalid_request` before the viewport takes effect.
A cursor from another incarnation is not compared.

### Bootstrap from a snapshot

The server takes the snapshot and the attachment's cursor `{cut, marker}`
at one instant, so the stream from the cursor continues the snapshot
exactly. On the channel:

1. `ATTACHED {offset: cut, marker, snapshot_bytes, ...}`;
2. `SNAPSHOT` frames carrying the snapshot bytes in order, split at
   arbitrary positions;
3. `SNAPSHOT_READY` once every byte through the end of the `READY` record
   has been sent;
4. the stream from the cursor, interleaved with the remaining `SNAPSHOT`
   frames, control and stream frames taking precedence;
5. `SNAPSHOT_END` after the last snapshot byte.

No stream frame is sent before `SNAPSHOT_READY`. Input is accepted from
`ATTACHED` on. The snapshot reflects every marker up to `marker`, so a
session whose stream has already ended sends no `EXITED`; the client reads
`session.status` and `session.exit`.

Client:

1. buffer `SNAPSHOT` bytes through the `READY` record. You can decode
   through `READY` and show the screen before `SNAPSHOT_READY` arrives;
2. feed `OUTPUT` to the terminal as it arrives;
3. buffer a whole step before calling the decoder. A short read makes it
   unusable. Buffer through `PAGE` or `FINISH`. After `PAGE`, also buffer
   through the next known record header, skipping unknown records. The
   header starts the next step unless it announces image placements, in
   which case the current step consumes the entire placement record.
   Native decoders also end a step at `KITTY_IMAGE_PAYLOAD`. The web
   decoder skips Kitty image records;
4. on `RESIZED` before `SNAPSHOT_END`: either hold all following stream
   frames until `SNAPSHOT_END`, then resize and apply them, or stop decoding
   history. A resize applied mid-history discards the remaining history.

The client's decoder must accept continuations up to
`limits.continuation`.

### Bootstrap by resuming

`ATTACHED {offset, marker}`, without `snapshot_bytes`, echoes the client's
cursor and is followed by the stream from it. The client keeps its
terminal.

### Stream frames

`OUTPUT`: payload is `offset u64` followed by PTY bytes. `offset` is the
stream offset of the first byte.

`RESIZED`: `{seq, offset, cols, rows}`. The client resizes its terminal
when the stream reaches `offset`. A report that does not change the size
emits no marker.

`EXITED`: `{seq, offset, exit}`. See [stream finality](#stream-finality).
Later `INPUT` and `VIEWPORT` fail with `not_running`.

A client tracks its cursor as it consumes frames. If an `OUTPUT` starts
at an unexpected offset, the client discards that frame and starts over
without `resume`. It either sends `CLOSE` and a new `OPEN` on the same
connection or drops the connection and sends `OPEN` on a new one. The
[usual channel reuse rule](#close-and-closed) still applies.

#### Stream finality

<!-- generated: rule stream-finality -->
Track each attachment separately. Only a successful `OPEN` starts a new
instance on that connection and channel. Neither a pending or rejected
request nor another `ATTACHED` after a gap starts one. Read the server's
stream frames in order across batches. Other frames, including snapshot
data, `GAP` and errors, do not advance or reset this rule.
Start in `streaming`. [Lean rule](spec/V2/Finality.lean)

| Phase     | Frame     | Next phase |
| --------- | --------- | ---------- |
| streaming | `OUTPUT`  | streaming |
| streaming | `RESIZED` | streaming |
| streaming | `EXITED`  | exited |
| exited    | `OUTPUT`  | forbidden |
| exited    | `RESIZED` | forbidden |
| exited    | `EXITED`  | forbidden |
<!-- end generated -->

This rule alone doesn't require the server to send `EXITED`. See
[bootstrap from a snapshot](#bootstrap-from-a-snapshot) for an exit
already reflected in the snapshot and [closing](#close-and-closed) for
when the attachment finishes.

### INPUT and VIEWPORT

`INPUT` carries bytes for the PTY. The server writes each frame as one unit,
never interleaved with another frame's bytes, so a frame should hold whole
key encodings. From a read-only attachment it fails with `read_only`.

A client never sends its own terminal's output as `INPUT`: the engine's
write-to-PTY effect (`GHOSTTY_TERMINAL_OPT_WRITE_PTY`) must be left unset
or discarded on a client to avoid duplicate replies. A client never resizes
its terminal except at a `RESIZED` marker; a local resize desynchronises
it from the stream and discards history.

When a client passes PTY bytes to an outer terminal, the first matching
reply within the client's time limit never reaches the program as `INPUT`.
The native CLI's limit is two seconds from when it recognizes the query.
At or after that point, a reply can reach the program because the CLI
cannot distinguish it from typing. Typing the same bytes first can also
use up the match.

`VIEWPORT` is `{cols, rows, cell_width?, cell_height?, profile?, intent?}`.
The `profile` has the same shape as in `OPEN`. Send `intent` (`follow` or
`claim`) only when `WELCOME.capabilities` includes `active-size`. Untagged
reports still participate normally. See [Size](#size). From a read-only
attachment a valid report fails with `read_only`.

The server keeps at most `limits.input_queue` bytes of pending input per
session. A frame that would exceed it is dropped with `input_overflow`.

### Slow attachments

The server never slows a session for an attachment. When the stream has
advanced more than `limits.ring` bytes past an attachment's cursor, or a
marker the cursor has not received is no longer retained, the server
sends `GAP {from, to}`, meaning bytes from `from` up to `to` were not
delivered, where `to` is the `offset` of the `ATTACHED` that follows, and
begins a new bootstrap from a snapshot on the same channel. The client
discards its terminal. If the bootstrap that followed a gap is still in
flight when this happens again, the server sends `ERROR too_slow`.

The server disconnects a client that stops reading when the queued bytes
exceed the [writer queue limit](spec/V2/Writer.lean). That limit does not
specify when the peer observes the disconnect.

### CLOSE and CLOSED

`CLOSED` is `{reason, message?}`. `CLOSE` detaches. The server answers
`CLOSED {reason: "closed"}`, unless another ending reached the attachment
first; the client may reuse the channel after that.
The server sends `CLOSED {reason}` on its own when the session is removed
(`removed`), the server stops (`stopping`), or a `detach` request, from
any connection, ends the attachment (`detached`, with the request's
`reason` as `message` when it gave one, control characters replaced by
`?`). A client does not attach again
by itself after `detached`. An attachment is finished when it has received the final
marker and, if bootstrapping, `SNAPSHOT_END`. An explicit `remove` sends
`CLOSED removed` without a grace period if all attachments have finished.
Otherwise it closes the finished attachments when it accepts the request
and schedules removal after `limits.remove_grace`. The session stays
listed as `exited` or `restored` during grace unless another removal wins.
Removal unlists the session and requests closure of the remaining
attachments. It deletes park files, not logs or exit records.

See [Errors](#errors) for the exceptions that refuse a frame without
ending an open attachment.

### Removal on exit

With `on_exit: remove`, the session's files are deleted when the stream
ends, and removal itself begins `limits.remove_grace` later, so a
short-lived session can still be opened or read. At that moment every
open attachment, finished or not, gets `CLOSED removed`.

## Size

A session has one size. Writable attachments report their viewport in
`OPEN` and `VIEWPORT`; each attachment's latest accepted report is recorded as its
`viewport` (see AttachmentInfo), and a read-only one makes none. The session's
size policy, `Session.size.policy`, decides what the reports do:

<!-- generated: rule size -->
[Parameters](spec/V2/Size.lean)

| Policy     | Size |
| ---------- | ---- |
| `latest`   | The most recent accepted report wins. `size.owner` is the `channel` of the attachment that made it, absent after a `resize` or once that attachment closes |
| `smallest` | The smallest `cols` and, separately, the smallest `rows` among the attachments' recorded viewports, recomputed at each report and when an attachment closes; unchanged while none has reported |
| `fixed`    | Reports are recorded and not applied |
<!-- end generated -->

A new session's policy is `latest` unless `create` sets `size_policy`.
`resize` applies its size under every policy; under `smallest` that size
holds until the next report or close recomputes it. Setting `smallest`
applies it at once; setting `latest` or `fixed` leaves the size until the
next report or `resize`. Setting any policy clears `owner`. The policy is
parked with the session and restored with it; `owner` is not.

Except for immediate claims under `latest`, the server coalesces accepted
`VIEWPORT` reports arriving within 25 ms, then
applies the policy, resizes its terminal, sets the PTY size, emits a mode
2048 report if enabled, and appends `RESIZED` to the stream when the size
changed. A report applied at once discards pending coalesced reports. A
coalesced report whose attachment closed meanwhile still sets the size
under `latest`, with no `owner`.
Resize requests from the program (CSI 8 t) are ignored. `session_changed`
follows when the size, `owner` or a recorded viewport changed.

Under `latest`, a client that knows when it is in use reports only while
in use. While inactive it omits `viewport` and `profile` from `OPEN`,
sends no `VIEWPORT` and follows `RESIZED`. The web client reports only
for a writable attachment while its page is visible and focused.

Clients should avoid needless reports. A writable client without a
reliable activity signal may offer its viewport on explicit attach. On
automatic reopen it omits both `viewport` and `profile` from `OPEN`. If
`WELCOME` advertises `active-size`, it may send a `VIEWPORT` with
`intent: "follow"` when its window changes or to report its size after
reopening under `smallest` or `fixed`. It may send `intent: "claim"`
before deliberate keyboard or paste input. Without that capability it
must not send either intent.

Under `latest`, a `follow` is accepted only from the owner or, if there
is no owner, the only writable attachment. A pending report from a
different attachment blocks it in either case. An ignored valid `follow`
changes nothing and emits no event. A `claim` takes the size
immediately, even after an explicit `resize`. Use `fixed` to pin the
size.

Under `smallest` and `fixed`, both intents are ordinary reports. Under
`smallest`, each recorded viewport keeps bounding the size until
replaced or its attachment closes.

The native CLI sends a claim before each batch of recognized typing or
the start of a bracketed paste. Mouse and wheel reports, focus changes
and recognizable terminal replies do not count. If the terminal sends
arrow keys for a wheel scroll, those keys count as typing.
The server processes a claim before the next `INPUT` on that
connection. The program need not finish redrawing before it reads the
key. An equal-size claim can change the owner without a `RESIZED` marker.

After an automatic reopen, the CLI sends one follow on the first
`ATTACHED` for a running session if the window changed while offline or
the policy is not `latest`. Switching to `smallest` uses the last accepted
sizes, which can be stale or missing until the next report. On a server
without `active-size`, the CLI retains the old behavior: a writable
reopen includes the viewport, window changes are untagged and typing
doesn't reclaim the size.

A report carries a size and may carry a `profile` and a cell size; what
it omits is unchanged (`resize` carries neither). The profile and the cell
size apply under every policy. The session's profile
and cell size are those of the latest accepted reports that carried them. They
persist while no attachment is open. They are not saved when the session
is parked, since there is no process to answer.
Default colours are not part of the stream: a client that
reports a profile sets the same defaults on its own terminal, as the server
does on the session's.

## Queries

Only the server handles queries from the PTY, according to this table.

<!-- generated: rule queries -->
[Parameters](spec/V2/Queries.lean)

| Query                           | Answer |
| ------------------------------- | ------ |
| DA1, DA2, DA3, DSR, CPR, DECRQM | From the server's terminal |
| Kitty keyboard, kitty graphics  | From the server's terminal |
| XTVERSION                       | `clankermux <version>` |
| XTGETTCAP                       | Ghostty's terminfo for `xterm-ghostty` |
| OSC 10, 11, 12                  | Effective foreground, background and cursor colours; fallbacks `#ffffff`, `#282c34` and `#ffffff` |
| CSI ? 996 n and mode 2031       | `profile.scheme`; else from `profile.bg` when set, dark below relative luminance 0.5; else no answer. With the mode enabled, attempt a report on a change to a known answer, never on clearing |
| XTWINOPS size reports           | Session size; the session's cell size, else 0 |
| OSC 7501 `?`                    | Supported; the effect is installed |
| OSC 52 read                     | Not answered |
<!-- end generated -->

The session profile supplies the defaults for OSC 10, 11 and 12 from
`fg`, `bg` and `cursor`, respectively. Missing values use the fallbacks
above. A program can override each colour with the corresponding OSC
command. Queries return the override if set, otherwise the default. A new
profile changes the defaults, not the overrides.
OSC 110, 111 and 112 reset the foreground, background and cursor,
respectively, to their current defaults.

Colour overrides do not affect the colour scheme. CSI ? 996 n queries
the scheme whether or not mode 2031 is set.

With mode 2031 enabled, the server attempts to queue a report to the PTY
each time the answer changes to a known scheme. Otherwise it attempts no
report. Applying a profile with neither `scheme` nor `bg` clears the answer
silently. CSI ? 996 n then gets no reply. Omitting the profile keeps the
current answer. The next known scheme counts as a change even if it
matches the one before the clear.

OSC 52 writes are not relayed by the server: every client's engine sees the
same bytes and raises its own clipboard effect, which the client applies or
ignores locally.

## Snapshot

Snapshots are Ghostty binary snapshots (`GHOSTSNP`) as produced by the
engine named in `WELCOME.engine`, including the `CONTINUATION` record. The
server keeps continuation tracking enabled on every terminal with the limit
`limits.continuation`. If a snapshot cannot be taken because tracking is
exceeded, the session keeps running and the server retries as output
arrives, for up to 5 s, then fails the attach or park with
`limit_exceeded`. A failed park keeps the previous park files.

A smaller scrollback limit can truncate history. At equal limits the
native and web clients account for differences in page size when decoding
history, including snapshots sent from macOS to WebAssembly.

## Persisted state

The state directory is `$XDG_STATE_HOME/clankermux`, or
`~/.local/state/clankermux` when unset. One server runs per state
directory: it holds an exclusive lock on `lock` in it for its lifetime and
exits if it cannot. Each generation under `sessions/<id>/` has mode
0700 and contains two files with mode 0600. `snapshot.ghostsnp` holds
the terminal and its retained history. `session.json` holds the park
format version (3), engine id, time of the save, session with its size
policy, program status records with `seen`, and the commands kept.
A park replaces the previous one atomically, so a crash leaves the
previous park or the new one.

Only sessions started with `create` are parked. A graceful stop terminates
managed commands (`run`) using the same cleanup as `stop`.

A running session is parked:

- after a change (output, input, a resize, a label, or its creation),
  once changes have been quiet for 2 s or 30 s after the first change
  since its last park, whichever comes first, but not within 5 s of the
  start of its last park. Its files are then at most 5 s behind once
  changes stop (2 s when it has not parked in the 5 s before) and 30 s
  behind while they continue, plus the park's own time;
- when its last attachment closes;
- every 5 minutes.

These times are the defaults; a server may be configured with others. A
park that fails is tried again at any of these. A session is also parked
once at the end of the stream with `on_exit: keep`, and on graceful stop
when it is not being removed; a stop deletes the files of sessions being
removed, then sends SIGHUP to each running session's process group.
Removing a session deletes `sessions/<id>/`.

When shutdown starts, the server requests cancellation of all managed
commands, including those still starting. It pauses routine saves and
waits for each accepted launch to fail or register. It also waits for
each accepted removal to finish its current step: scheduling removal
after grace, or removing the session. Removal can wait for exit
publication and file deletion. If a save was still using the removed
session's save lock, shutdown waits for it too. An automatic deletion
at exit and a removal starting after grace each count separately. The
server does not wait for a grace period to expire.

Only then does it wait up to seven seconds in total for command results
before starting the final terminal saves. Shutdown does not confirm that
a command finished. A stuck launch, removal or file operation can delay
those saves, SIGHUP and release of the state lock indefinitely. A removal
reply is not a guarantee that all file work has finished.

While the server stops, new `run`, `create`, `remove`, `OPEN`, `label` and `ack`
fail with `internal` if they reach the shutdown check. Without `--log-dir`,
`run` fails first with `invalid_request`. The shutdown check applies even
to an `ack` that would mark nothing and to sessions that are not parked.
For sessions it keeps, the final park includes labels and acknowledgements
accepted before shutdown, whatever the session's status. A successful
reply does not mean the change is already on disk.

On start, the server selects each session's newest complete generation.
A generation is incomplete if either required file is missing or is not
a regular file. If the server cannot finish listing the generations or
checking a file needed to choose one, it warns and skips that session
without deleting anything in its directory. It does the same if it cannot
read the selected metadata or if the version, engine id or session id
does not match. A later restart tries again.

For sessions it loads, `status` is `exited` if the process had exited
and `restored` otherwise. Lowering limits on restart does not trim saved
labels, `cwd`, `argv`, durable status records or command history to the
new limits. The saved size policy still applies. `read` decodes the
snapshot on demand for `screen`, `history` and `alternate`.
Stream bytes are not parked, so `tail` and `last_command` have none.
`OPEN` streams the snapshot as a bootstrap with no stream frames after
`SNAPSHOT_END`.

## Carriers

Frames are carried on any ordered reliable byte stream. The server always
listens on its Unix socket; the other carriers are added to it.

<!-- generated: rule carriers -->
[Parameters](spec/V2/Listener.lean)

| Carrier     | Rule |
| ----------- | ---- |
| Unix socket | `$XDG_RUNTIME_DIR/clankermux/sock`, or `sock` in the state directory if `XDG_RUNTIME_DIR` is unset or empty. The server requests 0700 when creating directories, leaves existing directories unchanged and sets the socket mode to 0600. The server closes a connection if the peer UID differs from its own. |
| TCP         | Plaintext. The server binds only to the host's tailnet address from the Tailscale local API. Default port 7437. |
| SSH         | `clankermux --stdio` on the remote host relays frames between its stdio and its local Unix socket. |
| WebSocket   | TLS only. The server binds to the tailnet address or loopback. One frame per binary message. The server requires an allowed `Origin`; an empty allowlist refuses every origin. Default port 7438. |
<!-- end generated -->

The [exporter](spec/Export.lean) supplies the policy text. See
[carrier coverage](spec/coverage/connection.md) for the checks on peer
identity, listener selection, framing and origins.

The TCP and WebSocket defaults apply when `serve` receives `--tcp` or
`--ws` without a value. Omitting the flag leaves that listener off.
The [trusted proxy](#trusted-proxy) is a separate plaintext listener.

A WebSocket upgrade is accepted on any request path; a refused `Origin`
gets HTTP 403. The TLS handshake and the upgrade count against
`limits.hello_timeout`. A binary message that is not exactly one frame, or
a text message, is a protocol error: `ERROR protocol_error` on channel 0,
then the close, as on any carrier. Configured origins are compared in the
form browsers send them (lowercase scheme and host, no default port, no
trailing slash).

Over TCP and WebSocket, trust is the tailnet policy alone: any process on
any node the policy admits, under any user on that node, can do everything
the server's user can. The `Origin` allowlist only keeps pages from other
origins, open in a browser on an admitted node, off the server. This is a
deliberate trade-off for version 2.

### Trusted proxy

`serve --proxy-port PORT` adds a plaintext WebSocket listener on 127.0.0.1
using the same binary framing. Only use it on a single-user host where
every local process is trusted. The proxy must authenticate callers,
validate browser origins, terminate TLS and replace any client-supplied
`X-Clankermux-Access` header. The listener requires exactly one value and
rejects missing, repeated or invalid headers with HTTP 403. This header
selects permissions. It is not a credential.

To share one terminal, set `X-Clankermux-Access: watch:<id>` or
`X-Clankermux-Access: interact:<id>` using the full session UUID as
returned by the server. Pass that same ID to the client. The connection
advertises `session-scoped` in `WELCOME.capabilities`. Open the session
directly. An `OPEN` for any other ID returns `invalid_request` and leaves
the channel free. A scoped connection can only request methods in the
[`scoped` list](spec/V2/access.json), with `params.session` set to that ID.
The server rejects other requests with `read_only` before decoding the
method's parameters.

Once a scoped browser mount sees the exit,
it keeps the final screen and result locally until detached, even after
server removal or disconnection. It no longer reconnects for that session.

The [Control table](#control) gives the minimum access for each method.
Without an ID the permissions apply across the server. A session ID
restricts that access; it never expands it.

* `watch` allows methods marked `watch`. All opens are read-only.
  The server validates the opening viewport but does not apply it.
  It rejects `INPUT` and `VIEWPORT`.
* `interact` adds writable attachments to the permissions of `watch`.
  It allows `send` only while the same connection has an open writable
  attachment to the target session.
  Typing in a shell can grant the full privileges of the server user.
* `control` permits all operations and cannot take a session ID.

To change the session or mode, reconnect through the proxy.

## Limits

The server announces its limits in `WELCOME.limits`. For `create`,
`record` and the first `subscribe`, only the default frame budget has
been verified. A `max_frame` far below the default is unsupported. With
such a limit, `create` can start a session or `subscribe` can register
the connection even if the reply is `limit_exceeded`.

`control_body` bounds client-sent JSON (including `create`'s `argv`).
`max_frame` bounds server-sent JSON:
the defaults for `control_body`, `records`, `text`, `label` and
`attachments` keep the largest `inspect` reply under the default
`max_frame`, and a `list` or `subscribe` page holds fewer than `page`
sessions when more would not fit (`next` still names the last one sent).

<!-- generated: rule default-limits -->
[Lean rule](spec/V2/Limits.lean)

| Field           | Default   | Meaning |
| --------------- | --------- | ------- |
| `max_frame`     | 1 MiB     | Payload bytes per frame. |
| `control_body`  | 64 KiB    | Client JSON payload bytes. |
| `ring`          | 4 MiB     | Retained stream bytes per session. |
| `input_queue`   | 1 MiB     | Pending input bytes per session. |
| `scrollback`    | 10 MiB    | Scrollback bytes per session. |
| `continuation`  | 8 MiB     | Continuation tracking bytes per session. |
| `label`         | 256 bytes | Label bytes. |
| `text`          | 2 KiB     | Bytes per `cwd`, `title`, and `pwd`. |
| `markers`       | 1024      | Retained markers per session. |
| `records`       | 187       | Program status records per session. |
| `commands`      | 64        | Commands kept per session. |
| `page`          | 32        | Sessions per `list` or `subscribe` reply. |
| `hello_timeout` | 10000 ms  | Milliseconds allowed for `HELLO`. |
| `remove_grace`  | 10000 ms  | Milliseconds before `on_exit: remove` removes. |
| `events`        | 4096      | Events retained for `subscribe {after}`. |
| `attachments`   | 16        | Open attachments per session. |
<!-- end generated -->

## Errors

`ERROR` is `{id?, code, message}`. On channel 0 with `id` it answers a
request. On channel 0 without `id` it precedes closing the connection.
The attachment rule below concerns an open attachment, not whether a
client should retry a failed `OPEN`.

<!-- generated: errors -->
On an attachment channel, `ERROR` ends the attachment except for `read_only`, `not_running`, `input_overflow`. These codes refuse the frame and keep the attachment open.

| Code                 | Meaning |
| -------------------- | ------- |
| `protocol_error`     | A connection error under Framing; the connection closes. |
| `version_mismatch`   | `HELLO.version` is not 2; the connection closes. |
| `invalid_request`    | Malformed payload, a field the protocol does not define, unknown method, an `OPEN` outside the connection's session scope, a resume marker above the session's latest, a `subscribe` `after` above the latest event, `read` with `scrollback` and a scope other than `screen`, invalid offset or byte limit for `tail`, `record` or `follow`, or invalid timeout for `follow`. |
| `limit_exceeded`     | `label`, `text`, `attachments` or the reply size limit exceeded, or a snapshot failed. |
| `no_such_session`    | No matching session, command or completed record. |
| `no_such_attachment` | `detach` named no open attachment of the session. |
| `not_running`        | The session is no longer running, the PTY has closed for input, or a wait reached the end of the stream without a match. |
| `running`            | `remove` on a running session. |
| `signal_failed`      | `end` or `signal` found no process to signal. |
| `engine_mismatch`    | Engine ids differ. |
| `channel_in_use`     | `OPEN` on a channel already in use. |
| `read_only`          | The connection lacks permission for this method, or `INPUT` or `VIEWPORT` targeted a read-only attachment. |
| `input_overflow`     | The input would exceed `limits.input_queue`. |
| `too_slow`           | Second gap during a bootstrap. |
| `cancelled`          | A `cancel` ended the request. |
| `scope_unavailable`  | `read` of `alternate` off the alternate screen, or of `last_command` with no command output marked. |
| `internal`           | The server failed, or is stopping. |
<!-- end generated -->

## Not in version 2

Process survival across a server restart; encryption of parked state;
authentication beyond socket ownership and tailnet policy; a WebTransport
carrier; idle parking that frees a live terminal;
images from before an attach; OSC 52 reads; input acknowledgements on attachment
channels.

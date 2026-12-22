# @gjermundgaraba/clankermux

The browser client of [clankermux](https://github.com/gjermundgaraba/clankermux): one connection to a server, speaking the clankermux protocol over its TLS WebSocket carrier from a module worker, and terminals on canvases mounted from it, the engine in the same worker.

The package includes `LICENSE` and `THIRD-PARTY-NOTICES.txt`. If you distribute the client or copy `ghostty-vt.wasm` into your application, ship the notices with it.

| Subpath | Exports |
| --- | --- |
| `.` | `connect`, `Client`, the `Terminal` it mounts, their types, `ClientError` |
| `./control` | `connectControl`, `connectSocket`, `ControlClient`, `UnixSocketTransport`, `Connection`, `Transport`, `ClientError`; runtime-agnostic control client without a `Worker` or WASM |
| `./worker` | `runWorker`, for the worker module; no DOM types |
| `./ghostty-vt.wasm` | the engine build the server's engine id names |
| `./proto`, `./renderer` | the protocol messages and the canvas renderer; `Methods` maps each method to its params and result types, and `Catalog` is what `describe()` answers: the server's methods, events, frames and error codes with their JSON Schemas |

```ts
// worker.ts, started as a module worker
import { runWorker } from "@gjermundgaraba/clankermux/worker";
runWorker(self);

// page
import { connect } from "@gjermundgaraba/clankermux";
import wasm from "@gjermundgaraba/clankermux/ghostty-vt.wasm?url";
const client = await connect({
  worker: new Worker(new URL("./worker.ts", import.meta.url), {
    type: "module",
  }),
  wasm,
  url: "wss://127.0.0.1:7438/",
});
const terminal = client.mount({
  canvas,
  container,
  session,
  font: "14px monospace",
  colors: () => ({ fg: "#d8dee9", bg: "#282c34", cursor: "#ffffff" }),
});
terminal.onLink((link) => console.log(link));
// Requests need the connection: once the client's link is connected.
let created = false;
client.onLink(async (link) => {
  if (link.state !== "connected" || created) return;
  created = true;
  const { id } = await client.create({ ...terminal.size(), on_exit: "keep" });
  terminal.attach(id);
});
```

One client shares a worker and WebSocket across all terminals on the page. Each mounted terminal uses one attachment.

On a session-scoped connection (`watch:<id>` or `interact:<id>`), mount the UUID supplied by the host and follow the terminal's `onLink`. If you mount a different ID, the terminal link ends with `invalid_request` and `retry: false`. You can call `terminal.attach(id)` with the correct ID on the same connection. The client skips discovery: there is no session list or event subscription. When `client.onLink` reports `connected` with `sessionScoped: true`, clear any previous session list without detaching the terminal. The client no longer replays the old list to new listeners. If a later connection supports discovery again, the client refreshes the list and resumes event replay. After the terminal sees the exit, it keeps the final screen read-only when the server removes the session.

## `connect`

`connect({url, worker, wasm, client?, shouldReconnect?})` starts the worker and resolves with the `Client` once the worker is ready (and the engine is loaded, when `wasm` is a string), before the connection is up: the worker connects, and after a loss reconnects, by itself, and the client's `onLink`, and each terminal's, says how that goes (below). Requests need a `connected` link. It rejects when the worker script or a static `wasm` cannot be loaded. An exception in the worker after that is the browser's to report: it costs the message being handled, and the client goes on. `url` may be a string or `() => string | Promise<string>`, resolved afresh on each connection attempt (for short-lived WebSocket tickets or changing upstream URLs). `wasm` may be a string URL or `(engine: string) => string | undefined | Promise<string | undefined>`, resolved from the server's `WELCOME.engine` so one page can serve multiple `ghostty-vt.wasm` builds for servers on different engine versions; the worker verifies the loaded binary's embedded engine id against `WELCOME.engine` and reconnects with the matching `HELLO.engine` when needed. `shouldReconnect(close, attempt)` decides whether to retry a WebSocket close (`attempt` is `0` when an established connection closed, or the failed attempt count from `1`); by default `4xxx` close codes (`4000`–`4999`) are not retried and all others are. `client` is the `{name, version}` the connection gives in `HELLO`, which the server lists in each session's `attachments`; `clankermux-web` and this package's version by default.

For streaming snapshots, use the packaged `ghostty-vt.wasm` or a compatible build. The worker needs `ghostty_snapshot_decoder_new`, the wasm32 `GhosttyReader` layout and a growable `__indirect_function_table`. It checks these when loading each engine, including builds selected by a dynamic `wasm` URL.

## `Client`

The browser `Client` wraps selected protocol methods. On unscoped connections it manages its own event subscription, and you can use `describe()` to see the full catalog. To call a method without a browser wrapper, such as `run`, use `ControlClient.call` from `./control` with the required permissions.

| Method | Protocol |
| --- | --- |
| `describe()`, `describe(method)` | `describe`: the catalog, or one method of it |
| `create(params?)` | `create`, all its params (`label`, `argv`, `cwd`, `env`, `cols`, `rows`, `on_exit`, `size_policy`); resolves with the session. It attaches nothing: `terminal.attach(id)` does. `terminal.size()` is the grid a terminal's container holds, to create at that size |
| `sessions()` | `list`, paged to its end |
| `list(after?)` | `list`, one page |
| `inspect(id)` | `inspect` |
| `end(id)`, `signal(id, name)`, `remove(id)` | `end` (SIGHUP), `signal`, `remove`; resolve with nothing |
| `label(id, text)` | `label`; resolves with the session |
| `resize(id, {cols?, rows?, policy?})` | `resize` |
| `send(id, {text \| keys \| data, paste?, wait?}, {signal?})` | `send`; resolves with `{at, wait?}`. Aborting `signal` requests cancellation of its wait (control access only) |
| `wait(id, until, {after?, timeout_ms?, signal?})` | `wait`; resolves with `{reason, at, exit?, match?, record?}`, a timeout being a result. Aborting `signal` sends `cancel`, and the wait rejects with `cancelled` |
| `read(id, {scrollback?, format?, scope?})` | `read` |
| `tail(id, after, {max_bytes?})` | `tail` |
| `ack(id, recordIds?)` | `ack` |
| `detach(id, channel, reason?)` | `detach`: another attachment, by its `channel` in `attachments` |
| `onLink(listener)` | the connection's link: `connecting {attempt}`, `connected` (with no session) or `ended`, the connection-level rows of the tables below; the latest at once to a listener added later |
| `onSessions(listener)` | session list changes on unscoped connections |
| `onEvent(listener)` | events and replay gaps on unscoped connections |
| `mount(options)` | a `Terminal` on this connection |
| `reconnect()` | starts a fresh connection attempt immediately (resolving `url` again if it is a function), closing any open or pending connection and resetting backoff |
| `close()` | disposes the terminals and terminates the worker, which ends the connection |

A method rejects with a `ClientError`:

- `kind: "server"` when the server refuses, with `code` (and `server`, its `ERROR`): `no_such_session`, `not_running`, `running`, `cancelled` for a cancelled wait, and the rest of PROTOCOL.md's codes;
- `kind: "closed"` when there is no connection (before the first, between a loss and the reconnect, after the server ended it), when the connection is lost meanwhile, and after `close()`;
- `kind: "protocol"` for a malformed server frame or a request that exceeds the server’s advertised limits.

The clients use JavaScript numbers for offsets and sequence numbers. The binary `OUTPUT` parser rejects offsets above `Number.MAX_SAFE_INTEGER`. JSON decoding can silently round integers above that limit.

The browser and control clients check the UTF-8 byte length of the complete JSON request, including the id, method and parameters, against both `control_body` and `max_frame`. An oversized request fails locally without sending any of it or interrupting other calls on the same connection.

A request is not retried across a reconnect. `end` rejects with `not_running` when the session is not running (`exited`, `restored`): there is nothing to end. Closing a pane for good is `end` for a running session, then `remove` once it has exited (`wait(id, {exited: true})` says when), and `remove` alone for one that has exited, or that a previous server left `restored`. With `on_exit: "remove"` an ended session removes itself.

With control access, aborting a pending wait sends `cancel`. A cancelled wait rejects with `cancelled`. The server does not undo input. With `interact` or `interact:<id>`, `send` requires an open, writable attachment to that session on the same connection. Neither permission allows `cancel`. Set `wait.timeout_ms` to bound the wait; aborting alone may leave it pending.

## `Terminal`

`client.mount({session?, canvas, container, font, colors, scheme?, readOnly?, ackOnFocus?})` draws the session on `canvas` at the grid size that fits `container`. A `readOnly` terminal updates its screen locally and sends no input, viewport or colour profile.

With `ackOnFocus`, the terminal marks `done` and `error` records seen when the session requests attention for one of them. The terminal must have the keyboard and its window must have focus. It checks on gaining focus, attaching or resuming, and when the record or state requesting attention changes. The server requires control access for `ack`.

After a disconnect, the terminal waits for a resume or a new screen. The old screen alone isn't enough. When it decodes a new screen, it uses the session description from `ATTACHED` unless it received a later summary or removal for that session. If reopening fails or the terminal no longer has focus, it doesn't send an automatic `ack` then.

A repeated session summary or an `ack` reply alone doesn't trigger another request. A fresh report matching the record and state requesting attention does. If another check is due while a request is pending, the terminal checks once after success and sends only if it still has focus and the session still qualifies.

| Method | Does |
| --- | --- |
| `attach(session)` | Detaches the current session and attaches `session`; after a connection-level end (below), connects again first. |
| `detach()` | Detaches the session; the terminal stays, attached to none (`connected` with no session). |
| `focus()` | Focuses the terminal's input element, as focusing the canvas does. |
| `selection()` | The selected text, as the last selection made copied it. |
| `paste(text)` | Pastes, bracketed when the program asked for it. |
| `scroll(rows)` | Scrolls the view through the history by `rows`, up when negative. |
| `scrollToLive()` | Back to the live screen. |
| `report()` | Reports the container's size, the colours and the scheme again. |
| `size()` | `{cols, rows}`: the grid the container holds now. |
| `dispose()` | Detaches, and removes the listeners and the input element; the client and its other terminals stay. |
| `onLink(listener)` | Each change of the link to the session (below). |
| `onScroll(listener)` | The rows between the bottom of the view and the live screen's (below), from the first frame on. |
| `onStatus(listener)` | The same moments as `onLink`, and more, as text for display. |
| `onCopy(listener)` | Each copy to the clipboard as it ends: copied, or failed and why (below). |

The `on*` methods return a function that removes the listener; a listener added after a change gets the latest at once, except `onCopy`'s, which is told only of copies after it.

## Keys and composed text

The terminal's input element is a textarea the mount places after the canvas: an input method composes only into an editable element. It is invisible, out of the tab order (`tabIndex = -1`) and ignores the pointer. Focusing the canvas (a click, `canvas.focus()`, a tab stop the page gives it) or calling `focus()` focuses the textarea, so `document.activeElement` is the textarea while the terminal has the keyboard: test for focus with `container.contains(document.activeElement)`, not `=== canvas`. Key events bubble from it through the container as they did from the canvas.

Typing and paste require a writable attachment to a running session. While reconnecting, the terminal drops input and reports it through `onStatus`. It never replays input after reconnecting. The server brackets each paste chunk independently when the program requests it. Detaching stops subsequent chunks without leaving the shell in paste mode.

- Keys go to the engine's key encoder, which follows the program's modes (cursor keys, the kitty keyboard protocol). The browser keeps Cmd (Meta) chords and Ctrl+Shift+V, its paste.
- Shift that made a key's text (`:`, `"`, `A`) is consumed, as a keyboard reports it: under the kitty protocol's disambiguation, which neovim asks for, the text goes as typed, on any layout; reporting all keys, the key is the layout's own character with Shift, and the shifted one is among the alternates when the program asks for them. Shift made the text when it is not the key's own character, as the browser's layout map has it (Chromium); for a key the map does not cover (the numpad, Space) or without a map (Safari, Firefox), when it is any text but a space.
- A key that belongs to an input method is left to it: one that is composing (`isComposing`), that it processes (`Process`, key code 229), or a dead key (`Dead`). The composition is shown at the cursor, in the terminal's colours, while it lasts, and its text is sent when it ends (`compositionend`). A key that ended a composition sends no release.
- Text inserted with no key that sent it (a dead key's character, the emoji picker, dictation) is sent as it is inserted (`beforeinput` `insertText`); a line break or a backward delete from such a source is sent as Enter or Backspace.
- Composed text goes to the program as UTF-8, as typed text does, not as a paste.

A page that holds input back (a pause) holds these events, which the terminal acts on: on the input element `keydown`, `keyup`, `beforeinput`, `compositionstart`, `compositionend`, `paste`, `beforecopy` and `copy`; on the canvas `mousedown`, `mousemove`, `contextmenu` (focus, selection, or mouse reports when the program asked for them; drags continue on `window` `mousemove`/`mouseup`) and `wheel` (scrollback, mouse wheel reports when tracking is on, or arrow keys on the alternate screen). macOS press-and-hold accents send the base letter on its keydown and then the accented one, as in xterm.js.

The Chromium test simulates composition and checks that the text stays visible. We haven’t tested composition with a real input method or in Safari or Firefox.

## `onSessions`

On unscoped connections, `client.onSessions(listener)` reports every session on the server at each change: a session created, exited or removed, and a `session_changed`, which the server sends when a session's label, size, size policy, attachments, title, working directory or attention changes. A listener added once the list is known gets it at once. `attachments` is the list of open attachments in the order they opened, each `{channel, client: {name, version}, read_only, viewport?: {cols, rows}, since, last_input?}`: `channel` is unique on the server, `client` the connecting page or program's own name, `viewport` its latest size report, `last_input` when it last typed (input alone sends no `session_changed`). `size` is `{policy, owner?}`, `owner` being the channel whose report sets the size under `latest`. The title is the program's (OSC 0 or 2), the working directory the one it reports (OSC 7, as a path), each empty until set, and both cleared by a full reset. A status line takes them from the session its terminal shows; the `session` of a `connected` link is the one `ATTACHED` described, and does not follow these changes.

Within one server incarnation, the worker can see the same session summary more than once or skip an intermediate state. When it applies pages and events in order, including gap-free replay from its cursor, a session doesn't go back to an older state unless it actually changed back. A `session_changed` can already show `exited` before `session_exited`. This isn't a snapshot across sessions. It doesn't cover `ATTACHED` or change what individual events such as `program_status_changed` report. Older servers can send stale summaries.

You can call `remove` as soon as `wait(id, {exited: true})` reports exit, without waiting for a listener. For a session started on this server incarnation, the server numbers `session_exited` before `session_removed`. Once the worker applies `session_removed`, no later live or replayed event in that incarnation adds the ID back. Older servers can send these events in reverse order.

A session's `attention`, when present, is the program status record that most wants the user (`{state, kind?, app?, msg?, record}`: `blocked`, then an unseen `error`, then an unseen `done`, then `working`), so a badge needs no request per session; a `session_changed` follows each change of it.

## `onEvent`

On unscoped connections, `client.onEvent(listener)` reports [server events](https://github.com/gjermundgaraba/clankermux/blob/main/PROTOCOL.md#events) across all sessions in `seq` order.

You may see removal without exit if you joined late, missed events in a gap or the server loaded the session at startup.

The worker sets its replay cursor to `latest` on the first subscription and on a gap. As it starts handling each event, the worker records its `seq` before posting the event to the page. This is the last event the worker counts as applied, whether or not a listener has run.

On reconnect, the worker sends `subscribe` with that sequence as `after` and the `WELCOME.incarnation` it came from. If replay is possible, the server sends missed events before later ones.

If the server restarted or no longer retains the missed events, the client refreshes the session list. Once `onSessions` has the current list, the event listener receives `{event: "gap", incarnation}`. A connection loss during the initial list or a refresh restarts the list on reconnect and preserves the event cursor.

## `onLink`

`terminal.onLink(listener)` reports each change of the terminal's link to its session, through the client's connection and the terminal's attachment. A terminal mounted later first gets the connection as it is then: `connecting` with the current attempt, or `connected` (and its own screen, if it names a session); after a connection-level end it connects again, as `attach` does.

```ts
type Link =
  | { state: "connecting"; attempt: number }
  | { state: "connected"; session: Session | undefined; sessionScoped?: true }
  | {
      state: "ended";
      reason: LinkEnd;
      code?: ErrorCode;
      message?: string;
      exit?: Exit;
      close?: SocketClose;
      retry: boolean;
    };
type LinkEnd =
  | "closed"
  | "removed"
  | "stopping"
  | "detached"
  | "exited"
  | "no_such_session"
  | "engine_mismatch"
  | "error";
type SocketClose = { code: number; reason: string };
```

`retry` means the worker reconnects or attaches again by itself, so a `connecting` or `connected` follows. Otherwise nothing follows until the page calls `client.reconnect()` or `terminal.attach()`. The connection is the client's, so a connection-level change (the first table) reaches every terminal except a scoped terminal showing its final screen. After a connection-level end (`retry: false`) there is no connection: the client's methods reject with `closed`, and `client.reconnect()`, a terminal's `attach`, or a terminal mounted then connects again (`connecting` from attempt 1). An engine that failed to load rejects `connect`.

| When | Link |
| --- | --- |
| A connection is opened: at `connect`, and at each reconnect | `connecting`, `attempt` from 1; it starts again at 1 once a server answers |
| A connection cannot be opened, or closes before `WELCOME`, and retry is allowed | nothing at once; the next `connecting` after a backoff |
| A connection cannot be opened, or closes before `WELCOME`, and retry is disallowed (`4xxx` or `shouldReconnect` returned `false`) | `ended closed` with `close: { code, reason }`, `retry: false` |
| The connection closes, and retry is allowed | `ended closed` with `close: { code, reason }`, `retry: true`, then `connecting` |
| The connection closes, and retry is disallowed (`4xxx` or `shouldReconnect` returned `false`) | `ended closed` with `close: { code, reason }`, `retry: false` |
| Dynamic `url` throws or rejects | `ended error` with its `message`, `retry: false` |
| Dynamic `wasm` provides no matching build for `WELCOME.engine` (returns `undefined`, throws, or loads a binary with a different engine id) | `ended engine_mismatch` with `code: "engine_mismatch"` and `message`, `retry: false` |
| Dynamic `wasm` fails to fetch or instantiate | `ended error` with its `message`, `retry: false` |
| The server refuses the handshake (`ERROR` before `WELCOME`, e.g. `version_mismatch`), or sends something else first | `ended error` with the code when there is one, `retry: false` |
| The server ends the connection (`ERROR` without an id, e.g. `protocol_error`) | `ended error` with the code, `retry: false` |
| `subscribe` fails on a live connection | `ended error`, `retry: false`; the worker closes the connection |

Once connected:

| When | Link |
| --- | --- |
| Connected with no session to attach | `connected`, `session: undefined` |
| A session's screen is shown: a snapshot's first screen, a resume, again after a gap, a re-attach or a reconnect | `connected` with the session as `ATTACHED` described it; `status` tells `running`, `restored` or `exited`. A reconnect to the same server resumes from the terminal's place in the stream (`onStatus` says `resumed`); one to a restarted server shows the session `restored` |
| A snapshot shows a session that has exited already | `connected`, then at once `ended exited` with its `exit`, `retry: false` (a resume onto such a session gets its `EXITED`, the next row, instead) |
| The session's program exits (`EXITED`) | `ended exited` with `exit`, `retry: false` |
| `CLOSED removed` | A scoped terminal that saw the exit keeps its screen and `ended exited` link. Otherwise `ended removed`, `retry: false`; the worker forgets the session |
| `CLOSED stopping` | `ended stopping`, `retry: true`; the connection's close follows, and the reconnect attaches the session again (as `restored`) |
| `CLOSED detached` (another client's `detach`) | `ended detached`, `retry: false`, `message` the reason it gave, if any; the worker forgets the session, so a reconnect does not take it back |
| `OPEN` refused, or the attachment ended, with `no_such_session` or `engine_mismatch` | `ended` with that reason and code, `retry: false` |
| The attachment ended with `invalid_request` | `ended error`, `retry: false` |
| The attachment ended with another error (`too_slow`, a snapshot that failed, `internal`) | `ended error` with the code, `retry: true`; the worker attaches again after a backoff |
| The stream lost its place (an `OUTPUT` at an unexpected offset) | `ended error`, `retry: true`; the worker attaches again afresh |
| Any other fault in the attachment's frames | `ended error`, `retry: false` |

Nothing fires for:

- the [errors that keep an attachment open](https://github.com/gjermundgaraba/clankermux/blob/main/PROTOCOL.md#errors);
- a gap, until its new screen fires `connected`;
- `attach` before its screen;
- `dispose`.

`reason: "closed"` is the connection's close. The worker detaches without waiting for the server's `CLOSED closed`, so that frame never shows up as a link change.

"The server ended an answered connection with an error, and nothing will reconnect" is `ended` with `reason: "error"` and `retry: false` after a `connected`, with no `connecting` after it. An attached session is the latest `connected` with a `session`.

## Selection and copy

The mouse selects on the canvas, and what it selects is copied to the clipboard when the button comes up, with no keystroke:

- a drag selects from the pressed cell to the pointer's, by cells (the half of a cell the pointer passed decides the last one);
- a double click selects a word and a triple click a line (a soft-wrapped line whole), and a drag after them extends by words or lines;
- a drag that leaves the canvas goes on, clamped to its edges; it does not scroll the history.

The text is the engine's: soft-wrapped lines are joined, trailing blanks on each line trimmed, and lines end with `\n`. The browser's copy (Cmd+C, or the Copy menu) copies the selection again, through a `copy` event on the input element, and so does Ctrl+Shift+C (without a selection Ctrl+Shift+C goes to the program as a key, and Ctrl+C is always the program's). `selection()` returns the selected text. Paste is unchanged.

The selection is the engine's, drawn inverted, and the engine keeps it on its cells:

- output that scrolls the selected rows up moves the selection with them;
- output that writes over the selected cells, or erases them (`clear`), leaves it on those cells; the text it copies stays the text selected at the release;
- scrolling the view moves it with the text; it can reach into the history and beyond the view;
- a resize reflows it with the text.

It is cleared by a click (a press that selects nothing), by input sent to the session (a key that sends something, a paste, composed text; not a modifier alone), by a switch to the alternate screen (it is not back when the program leaves it), by a full reset (RIS), and by a new screen (attaching, a gap).

The copy on release starts within `mouseup`, as Safari requires: `navigator.clipboard.write` with a `ClipboardItem` whose text arrives when the worker has it, a few milliseconds later; when nothing was selected it fails and the clipboard is left alone. Where `ClipboardItem` is missing, or takes no text to come, it is `writeText` once the text arrives, which a browser that wants the gesture still running may refuse; Cmd+C then copies. A `beforecopy` listener lets WebKit offer Copy on the empty input element while there is a selection. Where the browser keeps Ctrl+Shift+C for itself (a developer tools shortcut), Cmd+C or the Copy menu copies. When the program enables mouse tracking (modes 9, 1000, 1002, 1003, with SGR 1006 or another format), pointer clicks, drags/motion and wheel events go to the program instead of selecting locally; holding Shift overrides mouse tracking so the pointer still selects and copies locally.

### Copy outcome

`terminal.onCopy(listener)` tells the page what each copy to the clipboard came to, once it is known:

```ts
type Copy =
  | { ok: true; source: CopySource; chars: number }
  | {
      ok: false;
      source: CopySource;
      reason: "refused" | "timeout" | "unavailable";
      chars?: number;
      message?: string;
    };
type CopySource = "release" | "keys" | "browser" | "program";
```

- `source`: `release`, the selection copied as the button came up; `keys`, Ctrl+Shift+C; `browser`, the browser's own copy (Cmd+C, the Copy menu); `program`, the program's OSC 52 write.
- `chars` is the text's length in characters (code points). A program copy does not change `selection()`.
- `ok: true` once the browser's write resolved (for `browser`, once the `copy` event's data was set).
- `refused`: the browser rejected the write, `message` its error (`NotAllowedError: …`): a permission denied, a document without the focus, an Electron shell that does not allow it. `timeout`: the copy did not finish within two seconds (the worker's text or the write); without the worker's text it has no `chars`. `unavailable`: the page has no `navigator.clipboard` (it is not a secure context).
- A release that selected nothing (a click) is no copy and tells nothing; nor does a release whose copy a newer one replaced before its text arrived. Each copy is told once.

A page shows a brief notification on `ok: true` ("Copied 42 characters"), and on a failure says the clipboard did not take it (with Cmd+C as the way to try again, since the browser's own copy is the one a browser that refuses `navigator.clipboard` still allows). A mouseup with `selection()` is no substitute: it says nothing about whether the write succeeded. `program` copies arrive without the user's gesture, which a browser may refuse; a page that announces only the user's copies leaves them out. Copying is tested in headless Chrome only, not in Safari, Firefox or Electron.

## Scrollback

The terminal holds the session's history (the server sends what it keeps with the screen), and the view scrolls through it:

- the wheel over the canvas, in whole rows (a trackpad's pixels add up until they make one; Ctrl+wheel stays the browser's zoom);
- Shift+PageUp and Shift+PageDown, a screen at a time; Shift+Home and Shift+End, to the top of the history and back to the live screen.

Output while the view is scrolled back leaves it where it is. Any input that sends something (a key, a paste, composed text) brings it back to the live screen first; a modifier alone does not. The alternate screen of full-screen programs (`vim`, `less`) has no history: there Shift+PageUp and the rest go to the program as keys, and the wheel sends the up and down arrow keys while the program leaves alternate scroll (mode 1007) on, as it is by default, or nothing.

While the view is scrolled back the canvas draws a mark at its right edge, the view's share of the history and its place in it. `onScroll(rows)` reports, on the first frame and then at each change, the rows between the bottom of the view and the live screen's: above 0 when scrolled back (it grows as output arrives meanwhile), 0 at the live screen.

## Size between clients

A session has one size, and under the default size policy, `latest`, the server applies the latest report (PROTOCOL.md, "Size"); under `smallest` it takes the smallest columns and rows among the attachments' reports, and under `fixed` only a `resize` request changes it, the reports being recorded but not applied. A writable terminal reports its container's size, its colours and its scheme only while its page is visible and its window has the focus (`document.visibilityState === "visible"` and `document.hasFocus()`). It reports again when the page is shown or its window focused, even at an unchanged size, and when the session was resized to another client's size while the page kept its focus (the user went to another machine and came back), at the page's next input: a key or text that sends something, a paste, a click on the canvas, the wheel. So under `latest`, with the same session open in several tabs or on several machines, the session takes the size of the one you look at, and a hidden or unfocused one never resizes it: its `OPEN` carries no viewport, it sends no `VIEWPORT`, and its canvas shows the session's size, clipped or with a margin. `report()` follows the same rule. `size()` is the container's grid, focused or not, for a `create` at that size. A headless browser counts only its newest page as visible and focused, and a terminal in an iframe has the focus only once the frame does; such a page does not size the session until then.

## Colour scheme

The terminal reports a colour scheme, `light` or `dark`, with its colours; programs read it through the colour scheme query (mode 2031). By default it is the canvas's own:

- the scheme the canvas's computed `color-scheme` names, when it names one of `light` and `dark` (`color-scheme: dark`, `only light`);
- otherwise (`normal`, `light dark`) the page's `prefers-color-scheme`.

It is reported again when the preference changes, and when an attribute changes on the canvas or an ancestor (a `class`, `style` or `data-*` that pins the page's scheme) and the scheme or the colours differ from the last report. A stylesheet swapped without an attribute change is not noticed; call `report()` after it.

To pin it, set `color-scheme` on the canvas (or an ancestor) in CSS, or pass `scheme: () => "dark"`, or a function of your own; it is read on every report.

## Control client (`./control`)

`@gjermundgaraba/clankermux/control` exports a control-only client that wraps `Connection` without a `Worker`, DOM, or WASM, sending `HELLO` without `engine`.

For a server started with `clankermux --socket /path/to/sock serve --log-dir /private/logs`, pass the same socket path to the control client. Use `call` for typed protocol requests, including `run`, `follow` and `stop`.

```ts
import { connectSocket } from "@gjermundgaraba/clankermux/control";

const client = await connectSocket("/path/to/sock");
try {
  const { session } = await client.call("run", {
    argv: ["/bin/echo", "hello"],
  });
  const result = await client.call("follow", {
    session,
    after: 0,
    timeout_ms: 1000,
  });
  console.log(result);
} finally {
  client.close();
}
```

`data` is base64. If there is no `exit`, follow again with `after: result.next_offset`. Cancelling a follow does not stop the command.

- `connectControl(transport, options?)` connects over any `Transport` (Node, Deno, Bun, workers, tests) and resolves with a `ControlClient`.
- `UnixSocketTransport` frames a `ByteSocket` (such as Node's `net.Socket`) with the wire header; `connectSocket(path, options?)` connects to a Unix socket path and completes `HELLO`/`WELCOME`.
- `ControlClient` exposes the same typed control methods as `Client` (`describe`, `create`, `sessions`, `list`, `inspect`, `end`, `signal`, `remove`, `label`, `resize`, `send`, `wait`, `read`, `tail`, `ack`, `detach`, plus `subscribe` and `call`), `onEvent`, `onEnd`, `welcome`, and `close`. Aborting `signal` requests cancellation. The server can cancel `wait`, the wait in `send`, and `follow` with control access.

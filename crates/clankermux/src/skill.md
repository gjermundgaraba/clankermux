# clankermux

clankermux runs terminal sessions on a server. A session is one program in
its own terminal (a PTY): it has an id (a UUID, never reused), a label you
may set, a size, a screen with history, and a status: `running`, `exited`
(with its exit code or signal), or `restored` (it was running when the
server last stopped; its screen is kept, its process is gone). Sessions
stay when you detach. People and agents can attach to the same session.

## Where you are

Inside a clankermux terminal, the server sets two environment variables:

- `CLANKERMUX_SESSION`: the id of the session it runs in.
- `CLANKERMUX_SOCKET`: the server's socket.

When they are set, `clankermux` commands talk to that server, and a
command that takes a session acts on this one when you leave out
`-s`/`--session`. When they are not set, you are not inside a session;
name the session with `-s`.

## Naming a session

`-s SESSION` is the full id; else a label, ignoring case; else four
or more characters from the start or the end of the id. `list` shows the
last six characters of each id. When it names no session or
several, the candidates are printed to stderr and the exit code is 3: pick
one by id. To keep an id, parse it from `--json` output rather than from
the human-readable listing.

## Logged commands

With `serve --log-dir DIR`, use `run` for a command whose output and exit
you need after removal. Pass an argument vector. By default stdin is at
EOF and stdout and stderr share a log. Add `"interactive":true` for a
terminal you can attach to by the same id. Neither mode saves a screen.

    clankermux api call run '{"argv":["/bin/echo","hello"]}'
    clankermux api call follow '{"session":"ID","after":0,"timeout_ms":1000}'

Keep the returned `session` and `log`. Pass `next_offset` as the next
`after`. Decode `data` from base64. If `start_offset` exceeds `after`,
the reply skipped bytes. `stop` requests termination; only an `exit` in
`follow` confirms completion. `incomplete` means output may be missing,
`unsaved` means the exit was not saved to disk. If `follow` returns
`no_such_session`, the outcome is unknown. Check the log before retrying.

## Commands

    clankermux list                          # every session, one line each, with what needs attention
    clankermux --json list                   # the same as JSON
    clankermux create --label build -- make  # start a session; prints its id
    clankermux create --size-policy fixed -- make   # keep its size across viewers (or latest, smallest)
    clankermux create --keep -- ./test.sh    # keep it listed after it exits
    clankermux create --wait -- make test    # run it, wait, exit with its status
    clankermux --json create --wait -- make test   # the same; prints {session, wait}
    clankermux inspect -s build              # one session as JSON: program status, attachments
    clankermux read -s build --scrollback 200   # its screen, with 200 history lines before it
    clankermux read -s build --scope last_command   # the last command's output (needs shell integration)
    clankermux read -s build --format html   # the screen as styled HTML (or vt)
    clankermux tail -s build --follow        # its output as plain text, as it comes
    clankermux send -s build 'make test' --enter   # type text, then Enter
    clankermux send -s build --keys ctrl+c      # keys by name: enter, tab, esc, up, f5, shift+tab, alt+x
    clankermux send -s build --paste "$(cat notes.txt)"  # a paste, as if pasted by a person
    clankermux send -s build --bytes < input.bin   # send stdin's bytes as they are
    clankermux send -s build 'make' --enter --wait-match 'error|done' --timeout 5m
                                             # send, then wait for what it prints
    clankermux wait -s build --exit          # wait for it to exit
    clankermux wait -s build --prompt        # wait for the shell's next prompt (OSC 133)
    clankermux wait -s build --status done,error   # wait for a program status (OSC 7501)
    clankermux wait -s build --quiet 2000    # wait until it prints nothing for 2 s
    clankermux label -s build release        # set the label
    clankermux resize -s build 120x40        # set the size (or 120x, x40)
    clankermux resize -s build --policy fixed   # only resize sets the size (or latest, smallest)
    clankermux detach -s build 42 --reason why  # close attachment 42, by its channel in inspect
    clankermux signal -s build INT           # send a signal by name
    clankermux end -s build                  # hang up its processes
    clankermux remove -s build               # delete an exited session
    clankermux ack -s build                  # mark its done and error reports seen
    clankermux --json events                 # initial session list, then one JSON event per line
    clankermux events --after 41 --incarnation ID   # the events after seq 41, then the live ones
    clankermux attach -s build               # attach this terminal (people, not agents)
    clankermux api list                      # the protocol's methods, from the server
    clankermux api describe send             # one method: params, result, errors, examples
    clankermux api call inspect '{"session": "ID"}'   # one request as it is; prints the result

Inside a session, leave `-s` out: `clankermux label building`.
`events` names the server's incarnation on stderr; `seq` counts from 1
again when the server restarts, so keep both to resume.

`send --keys` takes modifiers `ctrl`, `shift`, `alt` and `super`, joined
with `+` to a key (`ctrl+c`, `shift+tab`). Use `enter` and `esc` for
Return and Escape. An unknown key exits 2. The server's `send {keys}` accepts the same names
and refuses an unknown one with `invalid_request`.

A wait given with `send` starts before the text is written. Its `--status`
counts only a status set after the wait starts. If the server drops output
before the wait can search it, `--match` starts over at the oldest retained
byte. It sees the output as plain text, without colours or other
escape sequences, and that includes the terminal's echo of what you
typed: match on what only the program prints (`--match 'error|done'`
also matches the echo of `echo done`). Ctrl-C cancels a wait.

Outside a session, or with `--connect` or `--ssh`, name the session with
`-s`.

## The protocol underneath

Every command above is made of requests the server answers. When no
command does what you need, ask the server: `api list` names its
methods, and `api describe METHOD` shows one with every field of its
params and result, the errors it can answer and an example (`--json` for
its JSON Schemas). `api call METHOD JSON` sends one request as it is
(`-` reads the JSON from stdin) and prints the result as JSON. It never
assumes the session you are in: put `session` in the JSON. A refused
request exits 1, and a session the server does not know exits 3.

## Program status

A program reports its status with OSC 7501: `working`, `blocked` (it
needs you), `done`, `error` or `idle`, for itself or for named parts of
its work. `inspect` shows the reports. `done` and `error` reports carry
`seen`, false until `ack` marks them seen. A session's `attention` is its
most urgent report that wants someone: `blocked`, then an unseen `error`,
then an unseen `done`, then `working`. `list` prints it after the status.
Ack what you have dealt with; leave others' reports alone unless asked.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Done |
| 1 | Failed: the server refused the request, or the connection broke |
| 2 | Usage: arguments clap or the command cannot use, or no session given outside a session |
| 3 | The session named no session, or several |
| 4 | The server cannot be reached |
| 124 | A wait timed out |
| 130 | A wait was cancelled with Ctrl-C |
| child's | A wait that ended with the session's exit (`wait --exit`, `send --exit`, `create --wait`): its code, or 128 plus the signal's number; 1 for a `restored` session, which has none |

## Rules

- Do not end, signal or remove a session you did not create, and do not
  detach anyone or change a session's size policy, unless you are asked
  to.
- Never send input to a session you did not create unless you are asked
  to: someone may be typing in it.
- Keep the ids of the sessions you create, from `--json` output, and act
  on those ids; labels can repeat and can change.
- `read` before you act on what a session shows; its screen changes while
  you wait.
- Remove the sessions you created with `--keep` once you are done with
  them.

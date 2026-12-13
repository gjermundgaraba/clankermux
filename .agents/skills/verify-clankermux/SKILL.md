---
name: verify-clankermux
description: Verify Clankermux CLI and PTY sessions, server state, browser terminals, shared viewers, recovery and client APIs. Use for end-to-end checks, regression diagnosis and evidence before handing off Clankermux changes.
---

# Verify Clankermux

Start with the [feature map](features/README.md). Choose the affected entry points and the observations that would disprove the change. Run from the repository root on Linux or macOS. Use a disposable development account when exercising the demo's New session button. It starts that account's default shell, with its default working directory.

## Launch

Use the Rust toolchain in `rust-toolchain.toml`, Node from `.node-version`, pnpm from `web/package.json`, libclang with C23 support and Playwright Chromium. The input check uses `stty`, `dd` and `od`. Set `CHROME` only to use another Chromium binary. For a fresh checkout run the following.

```bash
mise install
just browsers
just check
just release-build
verify=.agents/skills/verify-clankermux/scripts/verify.mjs
"$verify" doctor
"$verify" all
```

`just check` is required for every commit. It builds the debug binary, fixtures, WASM and browser app. Rebuild the release CLI after Rust changes. For a focused web rerun with dependencies installed, run `just wasm` and `pnpm -C web/apps/client build` first. A binary's version can stay constant across commits.

Each invocation runs its own launch and teardown. Each journey gets a separate temporary directory, Unix socket, home and `XDG_STATE_HOME`. The runner starts `target/release/clankermux --socket "$socket" serve` from this empty directory. It waits for the listening announcement, checks the live API and checks the session list before seeding. Only the recovery journey reuses state during its own restart. It expects one known ID then. No existing socket, account token or session is used.

The browser journey serves the built assets with the [demo server](../../../web/apps/client/scripts/serve.ts) on a random loopback port. It starts the daemon with `--ws 127.0.0.1:0`, the exact page origin and the browser suite's [loopback TLS fixture](../../../web/packages/clankermux/test/client/fixtures/tls/). Readiness requires the full WebSocket URL and the demo's `connected, no session` state. Only the temporary Chromium instance ignores certificate errors. Concurrent runs may share completed builds. Avoid rebuilding assets during a run.

Local proof covers the native release binary, PTYs, the worker, WASM, the browser client and encrypted loopback WebSockets. A temporary file server replaces a hosted site. The local certificate replaces deployed TLS. External SSH, tailnet routing, certificate trust, reverse-proxy identity, release packaging, production environments and real display latency require separate evidence. No publishing or deployment is part of these checks.

## Doctor

Run `"$verify" doctor` first if startup or results look wrong. This launches a fresh instance with no sessions. The probes are read-only. They check the child PID, its private socket, `--json api describe read` against protocol 2 and the crate version, and `--json list` against the expected IDs. Every journey runs these checks on its own instance. A socket file can outlive its listener.

If the checks fail, inspect `actions.jsonl` in the printed directory for the server's stderr, exact arguments and response. Check the binary hash and revision, rebuild, and repeat the same command. A failure before startup may indicate missing build inputs. Keep the failure evidence and identify the missing precondition.

## Drive

```bash
"$verify" sessions
"$verify" output
"$verify" status
"$verify" restore
"$verify" attach
"$verify" browser
```

`all` runs these six journeys in order. For a complete pass also run `just check`. It includes the native attachment, transport and client suites in the map. A focused pass should cover every changed entry point. Record uncovered paths and the reason. For latency work add `just measure` on an idle machine and compare the same workload on both commits.

Use the release CLI for independent observations of browser state. In the browser use roles, names and the focusable `#screen` canvas. Wait for the matching session, text, attachment count or removal before each dependent action. Send only synthetic input to the run's own sessions. When adding a new case, keep the command and the observed effect together and use a bounded wait.

For stream or resume changes, run [verify-stream-retention](../verify-stream-retention/SKILL.md) to check byte and marker eviction. Pair it with [attach-resume](features/attachments.md) to see whether a reconnecting viewer gets the missing output or a fresh snapshot.

## Evidence

The executable prints a unique `.evidence/verify-clankermux/` subdirectory. `actions.jsonl` contains the revision, dirty paths, release binary hash, journey names, command arguments, exit codes, replies, server logs, browser actions, page URLs, accessibility snapshots and cleanup records. `passed.json` appears only after all requested journeys pass and their scratch directories are gone. Inspect the PNGs alongside the CLI transcript. Confirm the typed text in the first viewer, the selected session and the light-to-dark change.

For a full pass, retain the supporting suite output separately. In Bash the following preserves the exit status through `tee`.

```bash
set -o pipefail
mkdir -p .evidence/verify-clankermux
proof=$(mktemp -d .evidence/verify-clankermux/checks.XXXXXXXX)
just check 2>&1 | tee "$proof/check.log"
```

Include the action, expected result, actual state, independent side effect, feature ID, entry point and artifact paths in the handoff. Keep failed attempts. Never infer coverage of an unrun route. Avoid shared credentials and real terminal history. Inspect logs, prompts and paths for private information before sharing.

## Cleanup

The runner closes Chromium and the page server, signals the event reader and daemon, waits for exit and removes only its own scratch directories. The event reader must stop on SIGTERM. The daemon must handle SIGTERM and exit with code zero. An early exit or a forced stop fails the run.

On interruption allow cleanup to finish. If the runner itself is killed, match the recorded PID, command and private socket to the live process before stopping that exact instance. Never stop processes by name or remove a shared state directory. Preserve the evidence and verify `cleaned` precedes `passed` for each completed journey.

## Helpers

[verify.mjs](scripts/verify.mjs) is the executable behind every `"$verify"` command above. It requires no new packages. The [feature map](features/README.md) points to the repository's PTY, carrier and Playwright suites for additional paths. Keep the executable, feature IDs and proof requirements in sync when behavior changes.

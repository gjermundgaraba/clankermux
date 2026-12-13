# Control clients and carriers

An application can discover and invoke session operations on a local socket or connect a terminal over a supported transport. Users expect equivalent results, cancellation and actionable errors.

## Sub-features

- `api-catalog` discovers methods and calls the server directly.
- `client-control` uses the standalone Node control client over Unix sockets.
- `carrier-live` connects native, WebSocket and browser clients and checks the permitted origin.
- `carrier-relay` covers the CLI relay and trusted-proxy boundaries with local fixtures.

## How to get to it (user POV)

Use `api list`, `api describe` or `api call` on the CLI. Native clients select `--socket`, `--connect` or `--ssh`. Node consumers import `connectSocket` or `UnixSocketTransport` from the package's `./control` export. Browser consumers use `connect` with a worker, WASM and WSS URL. A deployed proxy can supply its authorized access mode.

## Driving it with verify.mjs and the integration suites

**Preconditions**

Build both the native binary and the web workspace. Run `"$verify" doctor` and `"$verify" sessions` for the release catalog and an independent `api call inspect`. Run `"$verify" browser` for the packaged demo assets and a real loopback WSS connection.

- **Discover.** Run `pnpm -C web/packages/clankermux exec vitest run test/client/catalog.test.ts` to validate each advertised example against its schema. Run `cargo test -p server --test describe --test errors --test strict` and `cargo test -p clankermux --test cli` for live replies and distinguishable errors for invalid arguments, unknown targets and absent servers.
- **Control.** Run `pnpm -C web/packages/clankermux exec vitest run test/control/live.test.ts test/client/live.test.ts`. Confirm the negotiated protocol, creation, listing, label and geometry changes, output matching, subscription replay, abort handling and rejection of pending calls on close.
- **Carry.** Run `cargo test -p clankermux --test cli --test wss` for Rust session creation and listing over WSS and the stdio relay lifecycle. Run `cargo test -p server --test carriers` for WSS attachment, local TCP exchange, allowed and denied origins, frame boundaries and ping replies.
- **Check proxy access.** In `proxy_restricts_watch_and_interactive_connections`, both `watch` and `interact` must reject `create`, `record`, `ack` and unknown methods. Both must reject `send` before attachment. After attachment, only `interact` can send the paste. Verify it appears in the independent admin view.
- **Compare.** For a contract change run `just check`. It checks the generated protocol tables, Rust bindings, TypeScript types and the consuming applications. Compare the same session's ID and geometry across the independent CLI and browser observations.

## Gotchas

The SSH test substitutes a local relay and the carrier tests use loopback endpoints. They cannot establish remote SSH, real tailnet identity, external proxy policy or production certificate renewal. A passing Unix-socket command also says nothing about an origin-specific WSS failure. Report those boundaries explicitly.

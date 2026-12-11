import type {
  Acked,
  Catalog,
  CreateParams,
  Description,
  Event,
  Method,
  Methods,
  Page,
  Peer,
  Read,
  ReadParams,
  ResizeParams,
  Sent,
  Session,
  Tail,
  Until,
  Waited,
} from "../proto/index.ts";

import { ClientError, type SocketClose } from "./connection.ts";
import type { SendInput, WaitOptions } from "../control/client.ts";
import { Listeners } from "./listeners.ts";
import { type MountHost, type MountOptions, type Terminal, mountOn } from "./mount.ts";
import type { Failure, Link, ToPage, ToWorker } from "./worker.ts";

export type { SendInput, WaitOptions };

export interface ConnectOptions {
  /** The server's WebSocket carrier, `wss://<node>:<port>/`, or a
   * function resolved on each connection attempt. */
  url: string | (() => string | Promise<string>);
  /** A module worker whose script calls `runWorker(self)`; the client
   * owns it from here. */
  worker: Worker;
  /** ghostty-vt.wasm, resolved against the page, or a function that
   * resolves the WASM URL (or `undefined` when unsupported) for the
   * server's `WELCOME.engine`. */
  wasm: string | ((engine: string) => string | undefined | Promise<string | undefined>);
  /** The name and version the client gives in `HELLO`, which the
   * session's `attachments` list; `clankermux-web` and this package's
   * version by default. */
  client?: Peer;
  /** Whether to reconnect after a WebSocket close (`attempt` is `0` when
   * an established connection closed, or the failed attempt count from
   * `1`). By default, `4xxx` close codes (`4000`–`4999`) are not retried
   * and all others are. */
  shouldReconnect?: (close: SocketClose, attempt: number) => boolean | Promise<boolean>;
}

interface ClientHooks {
  resolveUrl?: () => string | Promise<string>;
  resolveWasm?: (engine: string) => string | undefined | Promise<string | undefined>;
  shouldReconnect?: (close: SocketClose, attempt: number) => boolean | Promise<boolean>;
}

/** Events were lost: the server restarted (a new `incarnation`), or more
 * happened while the connection was down than it retains. The session
 * list was paged again, and `onSessions` has it. */
export interface EventGap {
  event: "gap";
  incarnation: string;
}

/**
 * Starts the worker and its connection to the server at `url`. Resolves
 * once the engine is loaded, before the connection is up: the worker
 * connects, and reconnects after a loss, by itself, and the client's
 * `onLink` (and each mounted terminal's) says how it goes. Rejects when
 * the worker or the engine cannot be loaded.
 */
export function connect(options: ConnectOptions): Promise<Client> {
  const resolveUrl = typeof options.url === "function" ? options.url : undefined;
  const resolveWasm = typeof options.wasm === "function" ? options.wasm : undefined;
  return new Promise((resolve, reject) => {
    const client = new Client(
      options.worker,
      (error) => {
        if (error === undefined) resolve(client);
        else reject(error);
      },
      {
        ...(resolveUrl && { resolveUrl }),
        ...(resolveWasm && { resolveWasm }),
        ...(options.shouldReconnect && { shouldReconnect: options.shouldReconnect }),
      },
    );
    client.post({
      type: "init",
      wasm: typeof options.wasm === "string" ? new URL(options.wasm, location.href).toString() : undefined,
      url: typeof options.url === "string" ? options.url : undefined,
      client: options.client,
      ...(options.shouldReconnect && { shouldReconnect: true }),
    });
  });
}

/**
 * One connection to a server: each method is the protocol method of the
 * same name, and rejects with a `ClientError` (the server's `code`, or
 * `closed` when there is no connection). Terminals mount from it and share
 * its connection.
 */
export class Client {
  private nextId = 1;
  private readonly pending = new Map<
    number,
    { resolve: (result: unknown) => void; reject: (err: Error) => void; done: () => void }
  >();
  private readonly mounts = new Map<number, { terminal: Terminal; receive: (message: ToPage) => void }>();
  private readonly sessionListeners = new Listeners<Session[]>();
  private readonly linkListeners = new Listeners<Link>();
  private readonly eventListeners = new Set<(event: Event | EventGap) => void>();
  private started = false;
  private closed = false;

  /** @internal Use `connect`. */
  constructor(
    private readonly worker: Worker,
    started: (error?: Error) => void,
    private readonly hooks: ClientHooks = {},
  ) {
    const failStartIfWorkerDidNotLoad = (e: ErrorEvent) => {
      if (this.started) return;
      e.preventDefault();
      started(new Error(`the worker failed: ${e.message || "it did not load"}`));
      this.close();
    };
    worker.onerror = failStartIfWorkerDidNotLoad;
    worker.onmessage = (e: MessageEvent<ToPage>) => {
      const message = e.data;
      switch (message.type) {
        case "ready":
          this.started = true;
          started();
          break;
        case "failed":
          started(new Error(message.message));
          this.close();
          break;
        case "url":
          void this.resolveUrl(message.id);
          break;
        case "wasm":
          void this.resolveWasm(message.id, message.engine);
          break;
        case "shouldReconnect":
          void this.decideReconnect(message.id, message.close, message.attempt);
          break;
        case "reply": {
          const waiter = this.pending.get(message.id);
          this.pending.delete(message.id);
          waiter?.done();
          if (message.error) waiter?.reject(errorOf(message.error));
          else waiter?.resolve(message.result);
          break;
        }
        case "connection":
          this.linkListeners.emit(message.link);
          break;
        case "sessions":
          this.sessionListeners.emit(message.sessions);
          break;
        case "event":
          for (const listener of this.eventListeners) listener(message.event);
          break;
        case "gap":
          for (const listener of this.eventListeners) listener({ event: "gap", incarnation: message.incarnation });
          break;
        default:
          this.mounts.get(message.mount)?.receive(message);
      }
    };
  }

  /** @internal */
  post(message: ToWorker): void {
    if (!this.closed) this.worker.postMessage(message);
  }

  private async resolveUrl(id: number): Promise<void> {
    try {
      const url = await this.hooks.resolveUrl?.();
      if (typeof url !== "string") throw new Error("url resolver did not return a string");
      this.post({ type: "url", id, url });
    } catch (err) {
      this.post({ type: "url", id, error: err instanceof Error ? err.message : String(err) });
    }
  }

  private async resolveWasm(id: number, engine: string): Promise<void> {
    try {
      const wasm = await this.hooks.resolveWasm?.(engine);
      if (wasm === undefined || wasm === "") {
        this.post({ type: "wasm", id });
      } else {
        this.post({ type: "wasm", id, wasm: new URL(wasm, location.href).toString() });
      }
    } catch (err) {
      this.post({ type: "wasm", id, error: err instanceof Error ? err.message : String(err) });
    }
  }

  private async decideReconnect(id: number, close: SocketClose, attempt: number): Promise<void> {
    let retry = false;
    try {
      retry = Boolean(await this.hooks.shouldReconnect?.(close, attempt));
    } catch {
      retry = false;
    }
    this.post({ type: "shouldReconnect", id, retry });
  }

  private call<M extends Method>(
    method: M,
    params: Methods[M]["params"],
    signal?: AbortSignal,
  ): Promise<Methods[M]["result"]> {
    if (this.closed) return Promise.reject(new ClientError("closed", "closed"));
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      const cancelOnServer = () => this.post({ type: "cancel", id });
      const done = () => signal?.removeEventListener("abort", cancelOnServer);
      this.pending.set(id, { resolve: resolve as (result: unknown) => void, reject, done });
      this.post({ type: "request", id, method, params });
      if (signal?.aborted) cancelOnServer();
      else signal?.addEventListener("abort", cancelOnServer, { once: true });
    });
  }

  /** The server's catalog, or one method of it. */
  describe(): Promise<Catalog>;
  describe(method: string): Promise<Description>;
  describe(method?: string): Promise<Catalog | Description> {
    return this.call("describe", method === undefined ? {} : { method });
  }

  create(params: CreateParams = {}): Promise<Session> {
    return this.call("create", params);
  }

  /** Every session, `list` paged to its end. */
  async sessions(): Promise<Session[]> {
    const all: Session[] = [];
    for (let page = await this.list(); ; page = await this.list(page.next)) {
      all.push(...page.sessions);
      if (page.next === undefined) return all;
    }
  }

  /** One page of sessions, after the session id `after`. */
  list(after?: string): Promise<Page> {
    return this.call("list", after === undefined ? {} : { after });
  }

  inspect(session: string): Promise<Session> {
    return this.call("inspect", { session });
  }

  /** Hangs up the session's processes (SIGHUP). */
  async end(session: string): Promise<void> {
    await this.call("end", { session });
  }

  /** Sends `signal` (`HUP`, `INT`, `TERM`, `KILL`, ...) to the session's processes. */
  async signal(session: string, signal: string): Promise<void> {
    await this.call("signal", { session, signal });
  }

  /** Removes a session that is `exited` or `restored`. */
  async remove(session: string): Promise<void> {
    await this.call("remove", { session });
  }

  label(session: string, label: string): Promise<Session> {
    return this.call("label", { session, label });
  }

  /** Sets the size, the size policy, or both. */
  async resize(session: string, size: Omit<ResizeParams, "session">): Promise<void> {
    await this.call("resize", { session, ...size });
  }

  /** Text, keys or bytes to the session's program, with a wait armed
   * before they are written when `input.wait` is given; aborting
   * `options.signal` cancels that wait. */
  send(session: string, input: SendInput, options: { signal?: AbortSignal } = {}): Promise<Sent> {
    return this.call("send", { session, ...input }, options.signal);
  }

  /** Waits on the server until one of `until` holds, or the timeout,
   * which is a result. */
  wait(session: string, until: Until, options: WaitOptions = {}): Promise<Waited> {
    const { signal, after, timeout_ms } = options;
    return this.call(
      "wait",
      { session, until, ...(after !== undefined && { after }), ...(timeout_ms !== undefined && { timeout_ms }) },
      signal,
    );
  }

  /** The screen, or the scope and format asked for. */
  read(session: string, options: Omit<ReadParams, "session"> = {}): Promise<Read> {
    return this.call("read", { session, ...options });
  }

  /** The stream as text, from the offset `after`. */
  tail(session: string, after: number, options: { max_bytes?: number } = {}): Promise<Tail> {
    return this.call("tail", { session, after, ...options });
  }

  /** Marks the session's `done` and `error` records seen: all, or those named. */
  ack(session: string, recordIds?: string[]): Promise<Acked> {
    return this.call("ack", { session, ...(recordIds !== undefined && { record_ids: recordIds }) });
  }

  /** Ends another attachment, by its `channel` in the session's `attachments`. */
  async detach(session: string, channel: number, reason?: string): Promise<void> {
    await this.call("detach", { session, channel, ...(reason !== undefined && { reason }) });
  }

  /** The connection's link, at each change: `connecting` with its
   * attempt, `connected` (with no session), or `ended`, as a terminal's
   * `onLink` reports the connection-level changes. Requests need
   * `connected`. A listener added later gets the latest at once. */
  onLink(listener: (link: Link) => void): () => void {
    return this.linkListeners.add(listener);
  }

  /** Every session on the server, at each change; a listener added once
   * the list is known gets it at once. */
  onSessions(listener: (sessions: Session[]) => void): () => void {
    return this.sessionListeners.add(listener);
  }

  /** Each server event, in `seq` order, without loss across reconnects:
   * the ones missed while the connection was down are replayed, or an
   * `EventGap` says they cannot be. */
  onEvent(listener: (event: Event | EventGap) => void): () => void {
    this.eventListeners.add(listener);
    return () => void this.eventListeners.delete(listener);
  }

  /** Mounts a terminal on `options.canvas`, attached to `options.session`
   * if given, on this client's connection. */
  mount(options: MountOptions): Terminal {
    if (this.closed) throw new ClientError("closed", "closed");
    const id = this.nextId++;
    const host: MountHost = {
      send: (message) => this.post(message),
      disposed: () => void this.mounts.delete(id),
    };
    const mounted = mountOn(host, id, options);
    this.mounts.set(id, mounted);
    return mounted.terminal;
  }

  /** Starts a fresh connection attempt immediately, resolving `url` again
   * when it is a function. Closes any open or pending connection, resets
   * backoff, and resumes mounted terminals once connected. */
  reconnect(): void {
    this.post({ type: "reconnect" });
  }

  /** Disposes the terminals and terminates the worker, which ends the
   * connection; requests in flight reject with `closed`. */
  close(): void {
    if (this.closed) return;
    for (const { terminal } of [...this.mounts.values()]) terminal.dispose();
    this.closed = true;
    this.worker.onmessage = null;
    this.worker.terminate();
    for (const waiter of this.pending.values()) {
      waiter.done();
      waiter.reject(new ClientError("closed", "closed"));
    }
    this.pending.clear();
    this.sessionListeners.clear();
    this.eventListeners.clear();
    this.linkListeners.clear();
  }
}

function errorOf(failure: Failure): ClientError {
  return new ClientError(failure.kind, failure.message, failure.server, failure.close);
}

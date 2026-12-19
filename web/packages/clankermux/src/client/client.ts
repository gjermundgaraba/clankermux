import type { Event, Method, Methods, Peer, Session } from "../proto/index.ts";
import { ClientError } from "./connection.ts";
import type { SocketClose } from "./connection.ts";
import { Listeners } from "./listeners.ts";
import { mountOn } from "./mount.ts";
import type { MountHost, MountOptions, Terminal } from "./mount.ts";
import { SessionClient } from "./sessions.ts";
import type { Failure, Link, ToPage, ToWorker } from "./worker.ts";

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
  wasm:
    | string
    | ((engine: string) => string | undefined | Promise<string | undefined>);
  /** The name and version the client gives in `HELLO`, which the
   * session's `attachments` list; `clankermux-web` and this package's
   * version by default. */
  client?: Peer;
  /** Whether to reconnect after a WebSocket close (`attempt` is `0` when
   * an established connection closed, or the failed attempt count from
   * `1`). By default, `4xxx` close codes (`4000`–`4999`) are not retried
   * and all others are. */
  shouldReconnect?: (
    close: SocketClose,
    attempt: number
  ) => boolean | Promise<boolean>;
}

interface ClientHooks {
  resolveUrl?: () => string | Promise<string>;
  resolveWasm?: (
    engine: string
  ) => string | undefined | Promise<string | undefined>;
  shouldReconnect?: (
    close: SocketClose,
    attempt: number
  ) => boolean | Promise<boolean>;
}

/** Events were lost: the server restarted (a new `incarnation`), or more
 * happened while the connection was down than it retains. The session
 * list was paged again, and `onSessions` has it. */
export interface EventGap {
  event: "gap";
  incarnation: string;
}

/**
 * Resolves when the worker is ready, before the connection is up.
 * A fixed WASM URL loads at startup and a load failure rejects this call.
 * With a resolver, the worker waits for the server's engine id before
 * loading WASM. Follow connection and engine failures via `onLink`.
 */
export function connect(options: ConnectOptions): Promise<Client> {
  const resolveUrl =
    typeof options.url === "function" ? options.url : undefined;
  const resolveWasm =
    typeof options.wasm === "function" ? options.wasm : undefined;
  return new Promise((resolve, reject) => {
    const client = new Client(
      options.worker,
      (error) => {
        if (error === undefined) {
          resolve(client);
        } else {
          reject(error);
        }
      },
      {
        ...(resolveUrl && { resolveUrl }),
        ...(resolveWasm && { resolveWasm }),
        ...(options.shouldReconnect && {
          shouldReconnect: options.shouldReconnect,
        }),
      }
    );
    client.post({
      type: "init",
      wasm:
        typeof options.wasm === "string"
          ? new URL(options.wasm, location.href).toString()
          : undefined,
      url: typeof options.url === "string" ? options.url : undefined,
      client: options.client,
      ...(options.shouldReconnect && { shouldReconnect: true }),
    });
  });
}

/**
 * Mounted terminals share this client's connection. Protocol requests
 * reject with a `ClientError`: `server` for a refusal, `closed` without
 * a connection, or `protocol` for an oversized request or malformed frame.
 */
export class Client extends SessionClient {
  private nextId = 1;
  private readonly pending = new Map<
    number,
    {
      resolve: (result: unknown) => void;
      reject: (err: Error) => void;
      done: () => void;
    }
  >();
  private readonly mounts = new Map<
    number,
    { terminal: Terminal; receive: (message: ToPage) => void }
  >();
  private readonly sessionListeners = new Listeners<Session[]>();
  private readonly linkListeners = new Listeners<Link>();
  private readonly eventListeners = new Set<
    (event: Event | EventGap) => void
  >();
  private started = false;
  private closed = false;

  private readonly worker: Worker;
  private readonly hooks: ClientHooks;
  /** @internal */
  constructor(
    worker: Worker,
    started: (error?: Error) => void,
    hooks: ClientHooks = {}
  ) {
    super();
    this.worker = worker;
    this.hooks = hooks;

    const failStartIfWorkerDidNotLoad = (e: ErrorEvent) => {
      if (this.started) {
        return;
      }
      e.preventDefault();
      started(
        new Error(`the worker failed: ${e.message || "it did not load"}`)
      );
      this.close();
    };
    worker.onerror = failStartIfWorkerDidNotLoad;
    worker.onmessage = (e: MessageEvent<ToPage>) => {
      const message = e.data;
      switch (message.type) {
        case "ready": {
          this.started = true;
          started();
          break;
        }
        case "failed": {
          started(new Error(message.message));
          this.close();
          break;
        }
        case "url": {
          void this.resolveUrl(message.id);
          break;
        }
        case "wasm": {
          void this.resolveWasm(message.id, message.engine);
          break;
        }
        case "shouldReconnect": {
          void this.decideReconnect(message.id, message.close, message.attempt);
          break;
        }
        case "reply": {
          const waiter = this.pending.get(message.id);
          this.pending.delete(message.id);
          waiter?.done();
          if (message.error) {
            waiter?.reject(errorOf(message.error));
          } else {
            waiter?.resolve(message.result);
          }
          break;
        }
        case "connection": {
          if (
            message.link.state === "connected" &&
            message.link.sessionScoped
          ) {
            this.sessionListeners.forgetLatest();
          }
          this.linkListeners.emit(message.link);
          break;
        }
        case "sessions": {
          this.sessionListeners.emit(message.sessions);
          break;
        }
        case "event": {
          for (const listener of this.eventListeners) {
            listener(message.event);
          }
          break;
        }
        case "gap": {
          for (const listener of this.eventListeners) {
            listener({ event: "gap", incarnation: message.incarnation });
          }
          break;
        }
        default: {
          this.mounts.get(message.mount)?.receive(message);
        }
      }
    };
  }

  /** @internal */
  post(message: ToWorker): void {
    if (!this.closed) {
      this.worker.postMessage(message);
    }
  }

  private async resolveUrl(id: number): Promise<void> {
    try {
      const url = await this.hooks.resolveUrl?.();
      if (typeof url !== "string") {
        throw new TypeError("url resolver did not return a string");
      }
      this.post({ type: "url", id, url });
    } catch (error) {
      this.post({
        type: "url",
        id,
        error: error instanceof Error ? error.message : String(error),
      });
    }
  }

  private async resolveWasm(id: number, engine: string): Promise<void> {
    try {
      const wasm = await this.hooks.resolveWasm?.(engine);
      if (wasm === undefined || wasm === "") {
        this.post({ type: "wasm", id });
      } else {
        this.post({
          type: "wasm",
          id,
          wasm: new URL(wasm, location.href).toString(),
        });
      }
    } catch (error) {
      this.post({
        type: "wasm",
        id,
        error: error instanceof Error ? error.message : String(error),
      });
    }
  }

  private async decideReconnect(
    id: number,
    close: SocketClose,
    attempt: number
  ): Promise<void> {
    let retry: boolean;
    try {
      retry = Boolean(await this.hooks.shouldReconnect?.(close, attempt));
    } catch {
      retry = false;
    }
    this.post({ type: "shouldReconnect", id, retry });
  }

  protected call<M extends Method>(
    method: M,
    params: Methods[M]["params"],
    options?: { signal?: AbortSignal }
  ): Promise<Methods[M]["result"]> {
    if (this.closed) {
      return Promise.reject(new ClientError("closed", "closed"));
    }
    const signal = options?.signal;
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      const cancelOnServer = () => {
        this.post({ type: "cancel", id });
      };
      const done = () => signal?.removeEventListener("abort", cancelOnServer);
      this.pending.set(id, {
        resolve: resolve as (result: unknown) => void,
        reject,
        done,
      });
      this.post({ type: "request", id, method, params });
      if (signal?.aborted === true) {
        cancelOnServer();
      } else {
        signal?.addEventListener("abort", cancelOnServer, { once: true });
      }
    });
  }

  /** The connection's link, at each change: `connecting` with its
   * attempt, `connected` (with no session), or `ended`, as a terminal's
   * `onLink` reports the connection-level changes. Requests need
   * `connected`. A listener added later gets the latest at once. */
  onLink(listener: (link: Link) => void): () => void {
    return this.linkListeners.add(listener);
  }

  /** On unscoped connections, the session list at each change. A new
   * listener gets the list immediately if known. */
  onSessions(listener: (sessions: Session[]) => void): () => void {
    return this.sessionListeners.add(listener);
  }

  /** On unscoped connections, server events in `seq` order:
   * the ones missed while the connection was down are replayed, or an
   * `EventGap` says they cannot be. */
  onEvent(listener: (event: Event | EventGap) => void): () => void {
    this.eventListeners.add(listener);
    return () => {
      this.eventListeners.delete(listener);
    };
  }

  /** Mounts a terminal on `options.canvas`, attached to `options.session`
   * if given, on this client's connection. */
  mount(options: MountOptions): Terminal {
    if (this.closed) {
      throw new ClientError("closed", "closed");
    }
    const id = this.nextId++;
    const host: MountHost = {
      send: (message) => {
        this.post(message);
      },
      disposed: () => {
        this.mounts.delete(id);
      },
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
    if (this.closed) {
      return;
    }
    for (const { terminal } of this.mounts.values()) {
      terminal.dispose();
    }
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
  return new ClientError(
    failure.kind,
    failure.message,
    failure.server,
    failure.close
  );
}

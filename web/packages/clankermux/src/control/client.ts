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
  SendParams,
  Sent,
  Session,
  StreamCursor,
  SubscribeParams,
  Subscribed,
  Tail,
  Until,
  Waited,
  Welcome,
} from "../proto/index.ts";

import { ClientError, Connection, type Transport, hello } from "../client/connection.ts";
import { Listeners } from "../client/listeners.ts";

const DEFAULT_CLIENT = "clankermux-control";

/** `send`'s input: exactly one of `text`, `keys` and `data`. */
export type SendInput = Omit<SendParams, "session">;

export interface WaitOptions {
  /** The cursor to wait from; now by default. */
  after?: StreamCursor;
  timeout_ms?: number;
  /** Aborting it cancels the wait, which rejects with `cancelled`. */
  signal?: AbortSignal;
}

export interface ControlOptions {
  /** The name and version the client gives in `HELLO`; `clankermux-control`
   * and this package's version by default. */
  client?: Peer;
}

/**
 * Opens a control-only `Connection` over `transport` (sending `HELLO`
 * without `engine`) and returns a `ControlClient` wrapping it.
 */
export async function connectControl(transport: Transport, options: ControlOptions = {}): Promise<ControlClient> {
  const connection = await Connection.connect(transport, hello(options.client ?? DEFAULT_CLIENT));
  return new ControlClient(connection);
}

/**
 * Control client over a single `Connection`: each method is the protocol
 * method of the same name, and rejects with a `ClientError`. Works in any
 * JS runtime without a `Worker` or WASM.
 */
export class ControlClient {
  readonly connection: Connection;
  readonly welcome: Welcome;
  private readonly eventListeners = new Set<(event: Event) => void>();
  private readonly endListeners = new Listeners<ClientError>("replayLatest");

  constructor(connection: Connection) {
    this.connection = connection;
    this.welcome = connection.welcome;
    connection.onEvent = (event) => {
      for (const listener of this.eventListeners) listener(event);
    };
    connection.onEnd = (error) => {
      this.eventListeners.clear();
      this.endListeners.emit(error);
    };
  }

  /** Sends a typed protocol request; aborting `options.signal` sends `cancel`
   * for its request id while it is pending. */
  call<M extends Method>(
    method: M,
    params: Methods[M]["params"],
    options?: { signal?: AbortSignal },
  ): Promise<Methods[M]["result"]> {
    const { id, reply } = this.connection.request<Methods[M]["result"]>(method, params);
    const signal = options?.signal;
    if (!signal) return reply;
    let settled = false;
    const cancel = () => {
      if (settled) return;
      this.connection.call("cancel", { id }).catch(() => {});
    };
    if (signal.aborted) {
      cancel();
      return reply;
    }
    signal.addEventListener("abort", cancel, { once: true });
    return reply.finally(() => {
      settled = true;
      signal.removeEventListener("abort", cancel);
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
    return this.call("send", { session, ...input }, options);
  }

  /** Waits on the server until one of `until` holds, or the timeout,
   * which is a result. */
  wait(session: string, until: Until, options: WaitOptions = {}): Promise<Waited> {
    const { signal, after, timeout_ms } = options;
    return this.call(
      "wait",
      { session, until, ...(after !== undefined && { after }), ...(timeout_ms !== undefined && { timeout_ms }) },
      signal !== undefined ? { signal } : undefined,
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

  /** Starts `EVENT` frames on this connection, from now or replayed after
   * `params.after` in `params.incarnation`. */
  subscribe(params: SubscribeParams = {}): Promise<Subscribed> {
    return this.call("subscribe", params);
  }

  /** Each server event delivered on this connection after `subscribe`. */
  onEvent(listener: (event: Event) => void): () => void {
    this.eventListeners.add(listener);
    return () => void this.eventListeners.delete(listener);
  }

  /** Called when the connection ends; a listener added after it ended gets
   * the ending error at once. */
  onEnd(listener: (error: ClientError) => void): () => void {
    return this.endListeners.add(listener);
  }

  /** Closes the underlying connection; pending requests reject with `closed`. */
  close(): void {
    this.connection.close();
  }
}

import type {
  Acked,
  Catalog,
  CreateParams,
  Description,
  Method,
  Methods,
  Page,
  Read,
  ReadParams,
  ResizeParams,
  SendParams,
  Sent,
  Session,
  StreamCursor,
  Tail,
  Until,
  Waited,
} from "../proto/index.ts";

type WithoutSession<T> = T extends { session: string }
  ? Omit<T, "session">
  : never;

/** `send`'s input: exactly one of `text`, `keys` and `data`. */
export type SendInput = WithoutSession<SendParams>;

export interface WaitOptions {
  /** The cursor to wait from; now by default. */
  after?: StreamCursor;
  timeout_ms?: number;
  /** Aborting it cancels the wait, which rejects with `cancelled`. */
  signal?: AbortSignal;
}

export abstract class CatalogClient {
  protected abstract call<M extends Method>(
    method: M,
    params: Methods[M]["params"],
    options?: { signal?: AbortSignal }
  ): Promise<Methods[M]["result"]>;

  /** The server's catalog, or one method of it. */
  describe(): Promise<Catalog>;
  describe(method: string): Promise<Description>;
  describe(method?: string): Promise<Catalog | Description> {
    return this.call("describe", method === undefined ? {} : { method });
  }
}

export abstract class SessionClient extends CatalogClient {
  create(params: CreateParams = {}): Promise<Session> {
    return this.call("create", params);
  }

  /** Every session, `list` paged to its end. */
  async sessions(): Promise<Session[]> {
    const all: Session[] = [];
    for (let page = await this.list(); ; page = await this.list(page.next)) {
      all.push(...page.sessions);
      if (page.next === undefined) {
        return all;
      }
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
  async resize(
    session: string,
    size: WithoutSession<ResizeParams>
  ): Promise<void> {
    await this.call("resize", { ...size, session });
  }

  /** Text, keys or bytes to the session's program, with a wait armed
   * before they are written when `input.wait` is given; aborting
   * `options.signal` requests cancellation (control only). With interact
   * access, set `input.wait.timeout_ms` to bound the wait. */
  send(
    session: string,
    input: SendInput,
    options: { signal?: AbortSignal } = {}
  ): Promise<Sent> {
    return this.call("send", { ...input, session }, options);
  }

  /** Waits on the server until one of `until` holds, or the timeout,
   * which is a result. */
  wait(
    session: string,
    until: Until,
    options: WaitOptions = {}
  ): Promise<Waited> {
    const { signal, after, timeout_ms } = options;
    return this.call(
      "wait",
      {
        session,
        until,
        ...(after !== undefined && { after }),
        ...(timeout_ms !== undefined && { timeout_ms }),
      },
      signal === undefined ? undefined : { signal }
    );
  }

  /** The screen, or the scope and format asked for. */
  read(
    session: string,
    options: WithoutSession<ReadParams> = {}
  ): Promise<Read> {
    return this.call("read", { ...options, session });
  }

  /** The stream as text, from the offset `after`. */
  tail(
    session: string,
    after: number,
    options: { max_bytes?: number } = {}
  ): Promise<Tail> {
    return this.call("tail", { ...options, session, after });
  }

  /** Marks the session's `done` and `error` records seen: all, or those named. */
  ack(session: string, recordIds?: string[]): Promise<Acked> {
    return this.call("ack", {
      session,
      ...(recordIds !== undefined && { record_ids: recordIds }),
    });
  }

  /** Ends another attachment, by its `channel` in the session's `attachments`. */
  async detach(
    session: string,
    channel: number,
    reason?: string
  ): Promise<void> {
    await this.call("detach", {
      session,
      channel,
      ...(reason !== undefined && { reason }),
    });
  }
}

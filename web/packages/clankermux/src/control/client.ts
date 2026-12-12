import type { ClientError, Transport } from "../client/connection.ts";
import { Connection, hello } from "../client/connection.ts";
import { Listeners } from "../client/listeners.ts";
import { SessionClient } from "../client/sessions.ts";
import type {
  Event,
  Method,
  Methods,
  Peer,
  SubscribeParams,
  Subscribed,
  Welcome,
} from "../proto/index.ts";

const DEFAULT_CLIENT = "clankermux-control";

export interface ControlOptions {
  /** The name and version the client gives in `HELLO`; `clankermux-control`
   * and this package's version by default. */
  client?: Peer;
}

/**
 * Opens a control-only `Connection` over `transport` (sending `HELLO`
 * without `engine`) and returns a `ControlClient` wrapping it.
 */
export async function connectControl(
  transport: Transport,
  options: ControlOptions = {}
): Promise<ControlClient> {
  const connection = await Connection.connect(
    transport,
    hello(options.client ?? DEFAULT_CLIENT)
  );
  return new ControlClient(connection);
}

/**
 * Controls sessions over one `Connection` without a worker or WASM.
 * Protocol requests reject with a `ClientError`.
 */
export class ControlClient extends SessionClient {
  readonly connection: Connection;
  readonly welcome: Welcome;
  private readonly eventListeners = new Set<(event: Event) => void>();
  private readonly endListeners = new Listeners<ClientError>("replayLatest");

  constructor(connection: Connection) {
    super();
    this.connection = connection;
    this.welcome = connection.welcome;
    connection.onEvent = (event) => {
      for (const listener of this.eventListeners) {
        listener(event);
      }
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
    options?: { signal?: AbortSignal }
  ): Promise<Methods[M]["result"]> {
    const { id, reply } = this.connection.request<Methods[M]["result"]>(
      method,
      params
    );
    const signal = options?.signal;
    if (!signal) {
      return reply;
    }
    const cancel = () => {
      this.connection.call("cancel", { id }).catch(() => undefined);
    };
    if (signal.aborted) {
      cancel();
      return reply;
    }
    signal.addEventListener("abort", cancel, { once: true });
    return reply.finally(() => {
      signal.removeEventListener("abort", cancel);
    });
  }

  /** Starts `EVENT` frames on this connection, from now or replayed after
   * `params.after` in `params.incarnation`. */
  subscribe(params: SubscribeParams = {}): Promise<Subscribed> {
    return this.call("subscribe", params);
  }

  /** Each server event delivered on this connection after `subscribe`. */
  onEvent(listener: (event: Event) => void): () => void {
    this.eventListeners.add(listener);
    return () => {
      this.eventListeners.delete(listener);
    };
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

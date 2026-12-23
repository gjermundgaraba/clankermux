import {
  ENGINE,
  Engine,
  KeyEncoder,
  MouseEncoder,
  RenderState,
  SelectionGesture,
} from "../engine/index.ts";
import type {
  CellPoint,
  PackedFrame,
  KeyInput,
  MouseButton,
  MouseInput,
  MouseTracking,
  Terminal,
} from "../engine/index.ts";
import { ACKABLE_ATTENTION_STATES, FrameType } from "../proto/index.ts";
import type {
  ErrorMessage,
  Event,
  Exit,
  Page,
  Peer,
  Profile,
  Session,
  Size,
  Subscribed,
  Welcome,
} from "../proto/index.ts";
import { Attachment } from "./attachment.ts";
import type { Action } from "./attachment.ts";
import { ClientError, Connection, hello } from "./connection.ts";
import type { ErrorKind, SocketClose, Transport } from "./connection.ts";
import {
  attachmentOf,
  closedLink,
  endedWith,
  engineMismatchLink,
  lineOf,
  linkOf,
  initialMount,
  transition,
} from "./link.ts";
import type { Line, Link, MountEvent, MountSnapshot, Open } from "./link.ts";
import { Osc52Scanner } from "./osc52.ts";

export type { Link, LinkEnd, SocketClose } from "./link.ts";

/** A failed request, as it crosses to the page. */
export interface Failure {
  kind: ErrorKind;
  message: string;
  server?: ErrorMessage;
  close?: SocketClose;
}

/** What a mounted terminal starts with. `active`: the user is looking at
 * the page (below). */
export interface MountInit {
  session: string | undefined;
  viewport: Size;
  profile: Profile;
  active: boolean;
  /** Whether the document is visible, independently of focus. */
  visible: boolean;
  readOnly: boolean;
  ackOnFocus: boolean;
}

/** Messages from the page to the worker. */
export type ToWorker =
  | {
      type: "init";
      /** Static WASM URL, or `undefined` when the page resolves the WASM URL
       * per `WELCOME.engine` in answer to `{ type: "wasm" }`. */
      wasm: string | undefined;
      /** Static WebSocket URL, or `undefined` when the page resolves the URL
       * on each connection attempt in answer to `{ type: "url" }`. */
      url: string | undefined;
      client: Peer | undefined;
      /** When true, the worker asks the page `{ type: "shouldReconnect" }` on
       * each WebSocket close instead of using the default `4xxx` policy. */
      shouldReconnect?: boolean;
    }
  /** Starts a fresh connection attempt immediately, closing any open or
   * pending connection and resetting backoff. */
  | { type: "reconnect" }
  /** The page's answer to `{ type: "url", id }`. */
  | { type: "url"; id: number; url?: string; error?: string }
  /** The page's answer to `{ type: "wasm", id, engine }`. */
  | { type: "wasm"; id: number; wasm?: string; error?: string }
  /** The page's answer to `{ type: "shouldReconnect", id }`. */
  | { type: "shouldReconnect"; id: number; retry: boolean }
  /** A protocol request, answered by a `reply` with its `id`. */
  | { type: "request"; id: number; method: string; params: unknown }
  /** Requests cancellation of a pending wait (control only). */
  | { type: "cancel"; id: number }
  /** The terminals, each by the page's number for it. */
  | ({ type: "mount"; mount: number } & MountInit)
  | { type: "unmount"; mount: number }
  | { type: "attach"; mount: number; session: string }
  | { type: "detach"; mount: number }
  | { type: "key"; mount: number; input: KeyInput }
  | { type: "paste"; mount: number; text: string }
  /** The mouse on the canvas, `at` in cells of the viewport, fractions
   * included; `time` in ms, for double and triple clicks. A release has
   * the page's number for its copy, which the answer carries. */
  | {
      type: "select";
      mount: number;
      action: "press" | "drag";
      at: CellPoint;
      time: number;
    }
  | {
      type: "select";
      mount: number;
      action: "release";
      at: CellPoint;
      time: number;
      copy: number;
    }
  /** A pointer event forwarded to the session while mouse tracking is on. */
  | { type: "mouse"; mount: number; input: MouseInput }
  /** Text as typed, which no key sent: a composition's, the emoji picker's. */
  | { type: "text"; mount: number; text: string }
  /** The wheel: `rows` through the history, up when negative, or mouse
   * wheel ticks when tracking is on and Shift is not held. */
  | {
      type: "wheel";
      mount: number;
      rows: number;
      cols?: number;
      at?: CellPoint;
      shift?: boolean;
      ctrl?: boolean;
      alt?: boolean;
    }
  /** The view through the history: `rows` from where it is, up when
   * negative, or back to the live screen. */
  | { type: "view"; mount: number; rows: number | "live" }
  /** The page's size and profile. Only an `active` page, one the user is
   * looking at, reports them to the session: under the `latest` policy
   * the server applies the latest report, so the session takes the size
   * of the page in use. */
  | {
      type: "viewport";
      mount: number;
      size: Size;
      profile: Profile;
      active: boolean;
    }
  /** The terminal has the keyboard, and its window the focus, or not. */
  | { type: "focus"; mount: number; focused: boolean }
  /** Visibility is independent of focus: visible, unfocused pages still paint. */
  | { type: "visibility"; mount: number; visible: boolean }
  /** The page painted its one outstanding frame, or discarded it while hidden. */
  | { type: "painted"; mount: number }
  /** The page lost its drawing: send the whole screen again. */
  | { type: "repaint"; mount: number };

/** Messages from the worker to the page. */
export type ToPage =
  /** The worker initialized and loaded any fixed WASM URL. */
  | { type: "ready" }
  /** The worker could not load the engine at the fixed WASM URL. */
  | { type: "failed"; message: string }
  /** Asks the page to resolve the WebSocket URL for the next attempt. */
  | { type: "url"; id: number }
  /** Asks the page to resolve the ghostty-vt.wasm URL for `engine`. */
  | { type: "wasm"; id: number; engine: string }
  /** Asks the page whether to reconnect after a WebSocket close. */
  | { type: "shouldReconnect"; id: number; close: SocketClose; attempt: number }
  | { type: "reply"; id: number; result?: unknown; error?: Failure }
  /** The session list at each change on an unscoped connection. */
  | { type: "sessions"; sessions: Session[] }
  | { type: "event"; event: Event }
  /** Events were lost: the server restarted, or more happened while the
   * connection was down than it retains. `sessions` was paged again. */
  | { type: "gap"; incarnation: string }
  /** The connection's own link: `connecting`, `connected` with no
   * session, or `ended`. */
  | { type: "connection"; link: Link }
  | { type: "status"; mount: number; text: string }
  | { type: "link"; mount: number; link: Link }
  | { type: "frame"; mount: number; frame: PackedFrame }
  | { type: "clipboard"; mount: number; text: string }
  /** The selection's text, or undefined once there is none; with `copy`,
   * the answer to the release of that number, so the text (if any) goes
   * to the clipboard. Every release is answered. */
  | {
      type: "selection";
      mount: number;
      text: string | undefined;
      copy?: number;
    }
  /** The session's active mouse tracking mode, sent whenever it changes. */
  | { type: "mouse"; mount: number; tracking: MouseTracking };

/** The worker's end of the page's messages: `self` in a dedicated worker. */
export interface WorkerPort {
  postMessage(message: ToPage, options?: StructuredSerializeOptions): void;
  onmessage: ((e: MessageEvent<ToWorker>) => void) | null;
}

const SCROLL_KEYS: Record<string, number | "top" | "bottom"> = {
  PageUp: -1,
  PageDown: 1,
  Home: "top",
  End: "bottom",
};

const BACKOFF_MIN_MS = 250;
const BACKOFF_MAX_MS = 5000;
const APPLICATION_CLOSE_MIN = 4000;
const APPLICATION_CLOSE_MAX = 4999;
const ALTERNATE_SCROLL_MODE = 1007;
const SEND_REQUEST_OVERHEAD_BYTES = 1024;
const PASTE_BRACKETS_BYTES = "\u001B[200~\u001B[201~".length;

class Backoff {
  private ms = BACKOFF_MIN_MS;

  next(): number {
    const delay = this.ms;
    this.ms = Math.min(this.ms * 2, BACKOFF_MAX_MS);
    return delay;
  }

  reset(): void {
    this.ms = BACKOFF_MIN_MS;
  }
}

function closeOf(event: CloseEvent | undefined): SocketClose | undefined {
  return typeof event?.code === "number"
    ? { code: event.code, reason: event.reason ?? "" }
    : undefined;
}

function isRetryableClose(close: SocketClose | undefined): boolean {
  return (
    close === undefined ||
    close.code < APPLICATION_CLOSE_MIN ||
    close.code > APPLICATION_CLOSE_MAX
  );
}

function describeClose(close: SocketClose | undefined): string {
  if (!close) {
    return "closed";
  }
  return close.reason
    ? `closed (${close.code}): ${close.reason}`
    : `closed (${close.code})`;
}

class SocketTransport implements Transport {
  onMessage: ((bytes: Uint8Array) => void) | undefined;
  onClose: ((close?: SocketClose) => void) | undefined;

  private readonly socket: WebSocket;
  private constructor(socket: WebSocket) {
    this.socket = socket;

    socket.onmessage = (e: MessageEvent<ArrayBuffer>) =>
      this.onMessage?.(new Uint8Array(e.data));
    socket.onclose = (e: CloseEvent) => this.onClose?.(closeOf(e));
  }

  static connect(url: string, signal?: AbortSignal): Promise<SocketTransport> {
    return new Promise((resolve, reject) => {
      if (signal?.aborted === true) {
        reject(ClientError.closed("aborted"));
        return;
      }
      const socket = new WebSocket(url);
      socket.binaryType = "arraybuffer";
      const onAbort = () => {
        socket.onopen = null;
        socket.onclose = null;
        socket.close();
        reject(ClientError.closed("aborted"));
      };
      signal?.addEventListener("abort", onAbort, { once: true });
      socket.onopen = () => {
        signal?.removeEventListener("abort", onAbort);
        resolve(new SocketTransport(socket));
      };
      // WebSocket always fires close after error on a failed handshake; waiting for close preserves CloseEvent's code and reason.
      socket.onclose = (e: CloseEvent) => {
        signal?.removeEventListener("abort", onAbort);
        reject(ClientError.closed(`cannot connect to ${url}`, closeOf(e)));
      };
    });
  }

  send(bytes: Uint8Array<ArrayBuffer>): void {
    this.socket.send(bytes);
  }

  close(): void {
    this.socket.close();
  }
}

function refusedByServer(err: unknown): boolean {
  return (
    err instanceof ClientError &&
    (err.kind === "server" || err.kind === "protocol")
  );
}

function pasteChunkSize(limits: Welcome["limits"]): number {
  const bytesFittingAsBase64 =
    Math.floor((limits.control_body - SEND_REQUEST_OVERHEAD_BYTES) / 4) * 3;
  const size = Math.min(
    bytesFittingAsBase64,
    limits.input_queue - PASTE_BRACKETS_BYTES
  );
  if (size < 4) {
    throw new Error("Server limits are too small for a paste");
  }
  return size;
}

function failureOf(err: unknown): Failure {
  return err instanceof ClientError
    ? {
        kind: err.kind,
        message: err.message,
        ...(err.server && { server: err.server }),
        ...(err.close && { close: err.close }),
      }
    : {
        kind: "protocol",
        message: err instanceof Error ? err.message : String(err),
      };
}

class EngineMismatchError extends Error {}

type UrlReply = Extract<ToWorker, { type: "url" | "wasm" }>;

class Hub {
  readonly post: WorkerPort["postMessage"];
  constructor(post: WorkerPort["postMessage"]) {
    this.post = post;
  }

  engine: Engine | undefined;
  private initialized = false;
  private dynamicWasm = false;
  private staticUrl: string | undefined;
  private customReconnect = false;
  private client: Peer | string = "clankermux-web";
  conn: Connection | undefined;
  private connectionLink: Link = { state: "connecting", attempt: 1 };
  private statusText = "connecting";
  private attempt = 0;
  private generation = 0;
  private reconnectTimer: ReturnType<typeof setTimeout> | undefined;
  private connectAbort: AbortController | undefined;
  private pageRequestId = 0;
  private readonly engines = new Map<
    string,
    { engine: Engine; keys: KeyEncoder }
  >();
  private readonly pendingUrls = new Map<number, (reply: UrlReply) => void>();
  private readonly pendingReconnects = new Map<
    number,
    (retry: boolean) => void
  >();
  private readonly backoff = new Backoff();
  private channel = 0;
  readonly mounts = new Map<number, Mount>();
  private readonly sessions = new Map<string, Session>();
  private refreshing: "initial" | "gap" | undefined;
  private eventCursor: { incarnation: string; seq: number } | undefined;
  private readonly requests = new Map<
    number,
    { conn: Connection; wire: number }
  >();

  async init(message: Extract<ToWorker, { type: "init" }>): Promise<void> {
    this.staticUrl = message.url;
    this.dynamicWasm = message.wasm === undefined;
    this.customReconnect = message.shouldReconnect ?? false;
    if (message.client) {
      this.client = message.client;
    }
    if (message.wasm !== undefined) {
      try {
        this.activateEngine(await this.loadWasm(message.wasm));
      } catch (error) {
        this.post({
          type: "failed",
          message: `cannot load the engine: ${String(error)}`,
        });
        return;
      }
    }
    this.initialized = true;
    this.post({ type: "ready" });
    await this.connect(++this.generation);
  }

  keysFor(engine: Engine): KeyEncoder {
    const existing = this.engines.get(engine.id);
    if (existing && existing.engine === engine) {
      return existing.keys;
    }
    const keys = new KeyEncoder(engine);
    this.engines.set(engine.id, { engine, keys });
    return keys;
  }

  private activateEngine(engine: Engine): void {
    this.engine = engine;
    this.keysFor(engine);
  }

  answerUrl(reply: UrlReply): void {
    this.pendingUrls.get(reply.id)?.(reply);
  }

  answerReconnect(id: number, retry: boolean): void {
    const waiter = this.pendingReconnects.get(id);
    if (!waiter) {
      return;
    }
    this.pendingReconnects.delete(id);
    waiter(retry);
  }

  private linkAll(link: Link): void {
    this.connectionLink =
      link.state === "ended" && link.retry
        ? { state: "connecting", attempt: this.attempt + 1 }
        : link;
    this.post({ type: "connection", link });
    for (const mount of this.mounts.values()) {
      if (!mount.finalScreen) {
        mount.link(link);
      }
    }
  }

  private statusAll(text: string): void {
    this.statusText = text;
    for (const mount of this.mounts.values()) {
      if (!mount.finalScreen) {
        mount.status(text);
      }
    }
  }

  live(): Connection | undefined {
    return this.connectionLink.state === "connected" ? this.conn : undefined;
  }

  private refuse(err: unknown): void {
    if (err instanceof EngineMismatchError) {
      this.statusAll(`engine_mismatch: ${err.message}`);
      this.linkAll(engineMismatchLink(err.message));
      return;
    }
    this.statusAll(err instanceof Error ? err.message : String(err));
    this.linkAll(endedWith(err, false));
  }

  private endClosed(close: SocketClose | undefined, retry: boolean): void {
    this.statusAll(describeClose(close));
    this.linkAll(closedLink(close, retry));
  }

  private cancelConnect(): void {
    this.generation++;
    if (this.reconnectTimer !== undefined) {
      clearTimeout(this.reconnectTimer);
      this.reconnectTimer = undefined;
    }
    this.connectAbort?.abort();
    this.connectAbort = undefined;
    this.pendingReconnects.clear();
  }

  private scheduleReconnect(gen: number): void {
    this.reconnectTimer = setTimeout(() => {
      this.reconnectTimer = undefined;
      if (gen === this.generation) {
        void this.connect(gen);
      }
    }, this.backoff.next());
  }

  private resolveUrl(signal: AbortSignal, engine?: string): Promise<string> {
    return new Promise((resolve, reject) => {
      if (signal.aborted) {
        reject(ClientError.closed("aborted"));
        return;
      }
      const id = ++this.pageRequestId;
      const request: ToPage =
        engine === undefined
          ? { type: "url", id }
          : { type: "wasm", id, engine };
      const onAbort = () => {
        this.pendingUrls.delete(id);
        reject(ClientError.closed("aborted"));
      };
      signal.addEventListener("abort", onAbort, { once: true });
      this.pendingUrls.set(id, (reply) => {
        if (reply.type !== request.type) {
          return;
        }
        this.pendingUrls.delete(id);
        signal.removeEventListener("abort", onAbort);
        if (reply.type === "wasm") {
          if (reply.error !== undefined || reply.wasm === undefined) {
            reject(
              new EngineMismatchError(
                reply.error ??
                  `no ghostty-vt.wasm provided for engine ${engine}`
              )
            );
          } else {
            resolve(reply.wasm);
          }
        } else if (reply.error !== undefined || reply.url === undefined) {
          reject(new Error(reply.error ?? "url resolver returned no url"));
        } else {
          resolve(reply.url);
        }
      });
      this.post(request);
    });
  }

  private async loadWasm(url: string, signal?: AbortSignal): Promise<Engine> {
    const response = await fetch(url, signal ? { signal } : undefined);
    if (!response.ok) {
      throw new Error(`HTTP ${response.status}`);
    }
    return await Engine.load(await response.arrayBuffer());
  }

  private async loadEngineFor(
    engine: string,
    signal: AbortSignal
  ): Promise<Engine> {
    const cached = this.engines.get(engine);
    if (cached) {
      return cached.engine;
    }
    const wasmUrl = await this.resolveUrl(signal, engine);
    try {
      return await this.loadWasm(wasmUrl, signal);
    } catch (error) {
      if (signal.aborted) {
        throw ClientError.closed("aborted");
      }
      throw new Error(`cannot load engine ${engine}: ${String(error)}`, {
        cause: error,
      });
    }
  }

  private decideReconnect(
    gen: number,
    close: SocketClose | undefined,
    attempt: number,
    apply: (retry: boolean) => void
  ): void {
    if (!this.customReconnect) {
      apply(isRetryableClose(close));
      return;
    }
    const id = ++this.pageRequestId;
    this.pendingReconnects.set(id, (retry) => {
      if (gen === this.generation) {
        apply(retry);
      }
    });
    this.post({
      type: "shouldReconnect",
      id,
      close: close ?? { code: 1006, reason: "" },
      attempt,
    });
  }

  private async connectOnce(
    signal: AbortSignal,
    engine: string | undefined
  ): Promise<Connection> {
    const url = this.staticUrl ?? (await this.resolveUrl(signal));
    const transport = await SocketTransport.connect(url, signal);
    if (signal.aborted) {
      transport.close();
      throw ClientError.closed("aborted");
    }
    const closeOnAbort = () => {
      transport.close();
    };
    signal.addEventListener("abort", closeOnAbort, { once: true });
    try {
      return await Connection.connect(transport, hello(this.client, engine));
    } catch (error) {
      if (!(error instanceof ClientError && error.kind === "closed")) {
        transport.close();
      }
      throw error;
    } finally {
      signal.removeEventListener("abort", closeOnAbort);
    }
  }

  private async openConnection(signal: AbortSignal): Promise<Connection> {
    const sentEngine = this.engine?.id ?? ENGINE;
    const conn = await this.connectOnce(signal, sentEngine);
    if (!this.dynamicWasm) {
      return conn;
    }

    const targetEngine = conn.welcome.engine;
    if (this.engine?.id === targetEngine && sentEngine === targetEngine) {
      return conn;
    }

    let loaded: Engine;
    try {
      loaded = await this.loadEngineFor(targetEngine, signal);
    } catch (error) {
      conn.close();
      throw error;
    }

    if (signal.aborted) {
      conn.close();
      throw ClientError.closed("aborted");
    }

    if (loaded.id !== targetEngine) {
      conn.close();
      throw new EngineMismatchError(
        `loaded wasm engine ${loaded.id} does not match server engine ${targetEngine}`
      );
    }

    this.activateEngine(loaded);

    if (sentEngine === targetEngine) {
      if (conn.closed) {
        throw conn.closed;
      }
      return conn;
    }

    conn.close();
    const matched = await this.connectOnce(signal, loaded.id);
    if (matched.welcome.engine !== loaded.id) {
      matched.close();
      throw new EngineMismatchError(
        `server engine changed from ${loaded.id} to ${matched.welcome.engine} during handshake`
      );
    }
    return matched;
  }

  private handleConnectError(gen: number, attempt: number, err: unknown): void {
    if (!(err instanceof ClientError) || err.kind !== "closed") {
      this.refuse(err);
      return;
    }
    this.decideReconnect(gen, err.close, attempt, (retry) => {
      if (retry) {
        this.scheduleReconnect(gen);
      } else {
        this.endClosed(err.close, false);
      }
    });
  }

  private async connect(gen: number): Promise<void> {
    this.statusAll(this.eventCursor ? "reconnecting" : "connecting");
    this.linkAll({ state: "connecting", attempt: ++this.attempt });
    const { attempt } = this;
    const abort = new AbortController();
    this.connectAbort = abort;
    let conn: Connection;
    try {
      conn = await this.openConnection(abort.signal);
    } catch (error) {
      if (this.connectAbort === abort) {
        this.connectAbort = undefined;
      }
      if (gen !== this.generation) {
        return;
      }
      this.handleConnectError(gen, attempt, error);
      return;
    }
    if (this.connectAbort === abort) {
      this.connectAbort = undefined;
    }
    if (gen !== this.generation) {
      conn.close();
      return;
    }
    this.attempt = 0;
    this.backoff.reset();
    this.conn = conn;
    conn.onEnd = (err) => {
      if (this.conn !== conn) {
        return;
      }
      this.conn = undefined;
      for (const mount of this.mounts.values()) {
        mount.disconnected();
      }
      if (
        this.mounts.size &&
        [...this.mounts.values()].every((mount) => mount.finalScreen)
      ) {
        this.endClosed(err.close, false);
        return;
      }
      if (refusedByServer(err)) {
        this.refuse(err);
      } else {
        this.decideReconnect(gen, err.close, 0, (retry) => {
          if (retry) {
            this.linkAll(closedLink(err.close, true));
            this.scheduleReconnect(gen);
          } else {
            this.endClosed(err.close, false);
          }
        });
      }
    };
    conn.onEvent = (event) => {
      this.event(event);
    };
    const sessionScoped = conn.welcome.capabilities.includes("session-scoped");
    try {
      if (sessionScoped) {
        this.sessions.clear();
        this.refreshing ??= "initial";
      } else {
        await this.subscribe(conn);
      }
    } catch (error) {
      if (gen !== this.generation || this.conn !== conn) {
        return;
      }
      this.conn = undefined;
      conn.close();
      this.refuse(error);
      return;
    }
    if (gen !== this.generation || this.conn !== conn) {
      return;
    }
    this.connectionLink = {
      state: "connected",
      session: undefined,
      ...(sessionScoped && { sessionScoped: true }),
    };
    this.statusText = "connected";
    this.post({ type: "connection", link: this.connectionLink });
    for (const mount of this.mounts.values()) {
      mount.connected(conn);
    }
  }

  private async subscribe(conn: Connection): Promise<void> {
    const { incarnation } = conn.welcome;
    const cursor = this.eventCursor;
    const reply = await conn.call<Subscribed>(
      "subscribe",
      cursor ? { after: cursor.seq, incarnation: cursor.incarnation } : {}
    );
    if (!cursor || reply.gap === true) {
      this.eventCursor = { incarnation, seq: reply.latest };
      this.refreshing = cursor ? "gap" : "initial";
    }
    if (!this.refreshing) {
      return;
    }
    this.sessions.clear();
    let page: Page = reply.sessions
      ? { ...reply, sessions: reply.sessions }
      : await conn.call<Page>("list", {});
    for (;;) {
      for (const session of page.sessions) {
        this.sessions.set(session.id, session);
      }
      if (page.next === undefined) {
        break;
      }
      page = await conn.call<Page>("list", { after: page.next });
    }
    const refresh = this.refreshing;
    this.refreshing = undefined;
    this.postSessions();
    if (refresh === "gap") {
      this.post({ type: "gap", incarnation });
    }
  }

  private event(event: Event): void {
    const previousSeq = this.eventCursor?.seq;
    if (this.eventCursor) {
      this.eventCursor.seq = event.seq;
    }
    switch (event.event) {
      case "session_created":
      case "session_changed":
      case "session_exited": {
        this.updateSession(event.session.id, event.session);
        break;
      }
      case "program_status_changed": {
        const session = this.sessions.get(event.id);
        if (
          event.reason === "report" &&
          event.record.seen === false &&
          previousSeq !== undefined &&
          event.seq > previousSeq &&
          session?.attention?.record === event.record.id &&
          session.attention.state === event.record.state
        ) {
          for (const mount of this.mounts.values()) {
            mount.considerAck(session);
          }
        }
        break;
      }
      case "session_removed": {
        this.updateSession(event.id, undefined);
        break;
      }
      default: {
        break;
      }
    }
    this.post({ type: "event", event });
  }

  private updateSession(id: string, session: Session | undefined): void {
    const previous = this.sessions.get(id)?.attention;
    if (session) {
      this.sessions.set(id, session);
    } else {
      this.sessions.delete(id);
    }
    this.postSessions();
    const attention = session?.attention;
    const changed =
      previous?.record !== attention?.record ||
      previous?.state !== attention?.state;
    for (const mount of this.mounts.values()) {
      mount.sessionUpdated(id, changed);
    }
  }

  session(id: string): Session | undefined {
    return this.sessions.get(id);
  }

  private postSessions(): void {
    if (!this.refreshing) {
      this.post({ type: "sessions", sessions: [...this.sessions.values()] });
    }
  }

  nextChannel(): number {
    return ++this.channel;
  }

  async request(id: number, method: string, params: unknown): Promise<void> {
    const { conn } = this;
    if (!conn) {
      this.post({
        type: "reply",
        id,
        error: { kind: "closed", message: "not connected" },
      });
      return;
    }
    const { id: wire, reply } = conn.request(method, params);
    this.requests.set(id, { conn, wire });
    try {
      this.post({ type: "reply", id, result: await reply });
    } catch (error) {
      this.post({ type: "reply", id, error: failureOf(error) });
    } finally {
      this.requests.delete(id);
    }
  }

  cancel(id: number): void {
    const pending = this.requests.get(id);
    if (!pending || pending.conn !== this.conn) {
      return;
    }
    pending.conn.call("cancel", { id: pending.wire }).catch(() => undefined);
  }

  mount(id: number, init: MountInit): void {
    const mount = new Mount(this, id, init);
    this.mounts.set(id, mount);
    mount.status(this.statusText);
    const conn = this.live();
    if (conn) {
      mount.connected(conn);
    } else if (this.connectionLink.state === "connecting") {
      mount.link(this.connectionLink);
    }
    this.reconnectIfEnded();
  }

  unmount(id: number): void {
    this.mounts.get(id)?.dispose();
    this.mounts.delete(id);
  }

  reconnect(): void {
    if (!this.initialized) {
      return;
    }
    this.cancelConnect();
    const live = this.conn;
    if (live) {
      this.conn = undefined;
      for (const mount of this.mounts.values()) {
        mount.disconnected();
      }
      live.close();
    }
    this.attempt = 0;
    this.backoff.reset();
    void this.connect(this.generation);
  }

  reconnectIfEnded(): void {
    if (this.connectionLink.state !== "ended") {
      return;
    }
    this.reconnect();
  }
}

class Mount {
  private snapshot: MountSnapshot = initialMount;
  private reopenTimer: ReturnType<typeof setTimeout> | undefined;
  private summarySinceAttach = false;
  private pendingAck: { recheck: boolean } | undefined;
  private viewport: Size;
  private profile: Profile;
  private reportViewport: boolean;
  private visible: boolean;
  private readonly readOnly: boolean;
  private readonly ackOnFocus: boolean;
  private focused = false;
  private sizeTakenByOtherClient = false;
  private render: RenderState | undefined;
  private gesture: SelectionGesture | undefined;
  private mouseEncoder: MouseEncoder | undefined;
  private mouseTracking: MouseTracking = "none";
  private selected = false;
  private pendingInput = Promise.resolve();
  private readonly clipboard = new Osc52Scanner();
  private paintPending = false;
  private frameInFlight = false;
  private fullNext = false;
  private readonly backoff = new Backoff();

  private readonly hub: Hub;
  readonly id: number;
  constructor(hub: Hub, id: number, init: MountInit) {
    this.hub = hub;
    this.id = id;

    this.viewport = init.viewport;
    this.profile = init.profile;
    this.reportViewport = init.active && !init.readOnly;
    this.visible = init.visible;
    this.readOnly = init.readOnly;
    this.ackOnFocus = init.ackOnFocus;
    if (init.session !== undefined) {
      this.step({
        type: "page.attach",
        session: init.session,
        open: undefined,
      });
    }
  }

  private renderFor(engine: Engine): RenderState {
    if (this.render && (this.fullNext || this.render.engine !== engine)) {
      this.render.free();
      this.render = undefined;
    }
    this.fullNext = false;
    return (this.render ??= new RenderState(engine));
  }

  private mouseEncoderFor(engine: Engine): MouseEncoder {
    if (this.mouseEncoder && this.mouseEncoder.engine !== engine) {
      this.mouseEncoder.free();
      this.mouseEncoder = undefined;
    }
    return (this.mouseEncoder ??= new MouseEncoder(engine));
  }

  private get attachment(): Attachment | undefined {
    return attachmentOf(this.snapshot);
  }

  private get session(): string | undefined {
    return "session" in this.snapshot
      ? this.snapshot.session
      : lineOf(this.snapshot)?.session;
  }

  private post(message: ToPage, options?: StructuredSerializeOptions): void {
    if (this.snapshot.value !== "disposed") {
      this.hub.post(message, options);
    }
  }

  link(link: Link): void {
    this.post({ type: "link", mount: this.id, link });
  }

  status(text: string): void {
    this.post({ type: "status", mount: this.id, text });
  }

  connected(conn: Connection): void {
    this.step({ type: "hub.live", open: this.offer(conn) });
  }

  get finalScreen(): boolean {
    return (
      this.snapshot.value === "exited" &&
      this.snapshot.line.conn.welcome.capabilities.includes("session-scoped")
    );
  }

  disconnected(): void {
    if (!this.finalScreen) {
      this.step({ type: "hub.down" });
    }
  }

  private offer(conn: Connection): Open {
    return {
      conn,
      channel: this.hub.nextChannel(),
      fresh: new Attachment(this.hub.engine!),
    };
  }

  private offerIfLive(): Open | undefined {
    const conn = this.hub.live();
    return conn && this.offer(conn);
  }

  private step(event: MountEvent): void {
    const prev = this.snapshot;
    const next = transition(prev, event);
    if (next === prev) {
      return;
    }
    const attachment = attachmentOf(prev);
    if (attachment && attachment !== attachmentOf(next)) {
      this.close(attachment, lineOf(prev));
    }
    if (prev.value === "backoff") {
      clearTimeout(this.reopenTimer);
    }
    if (lineOf(prev) !== lineOf(next)) {
      this.pendingInput = Promise.resolve();
      this.pendingAck = undefined;
    }
    this.snapshot = next;
    if (next.value === "opening") {
      this.open(next.line);
    }
    if (next.value === "backoff") {
      this.reopenTimer = setTimeout(() => {
        this.step({ type: "reopen.due", open: this.offerIfLive() });
      }, this.backoff.next());
    }
    const link = linkOf(next);
    if (!link) {
      return;
    }
    if (link.state === "connected" && link.session === undefined) {
      this.status("no session");
    }
    this.link(link);
    if (link.state === "connected" && link.session) {
      if (this.summarySinceAttach) {
        this.recheck();
      } else {
        this.considerAck(link.session);
      }
    }
  }

  private open({ session, attachment, channel, conn }: Line): void {
    const resume = attachment.open(conn.welcome);
    const open = {
      session,
      ...(this.readOnly && { read_only: true }),
      ...(this.reportViewport && {
        viewport: this.viewport,
        profile: this.profile,
      }),
      ...(resume && { resume }),
    };
    if (this.reportViewport) {
      this.sizeTakenByOtherClient = false;
    }
    conn.open(channel, open, (frame) => {
      if (this.attachment !== attachment) {
        return;
      }
      let actions: Action[];
      try {
        actions = attachment.handle(frame);
      } catch (error) {
        this.status(String(error));
        this.step({ type: "attachment.threw", error });
        return;
      }
      if (frame.header.type === FrameType.Attached) {
        this.summarySinceAttach = false;
      }
      for (const action of actions) {
        this.apply(action);
      }
    });
  }

  private close(attachment: Attachment, line: Line | undefined): void {
    this.forgetSelection(attachment.term());
    this.mouseEncoder?.reset();
    this.setMouseTracking("none");
    if (line) {
      line.conn.release(line.channel);
      if (!line.conn.closed && !attachment.closed()) {
        line.conn.send(FrameType.Close, line.channel, new Uint8Array());
      }
    }
    attachment.free();
  }

  private apply(action: Action): void {
    switch (action.type) {
      case "screen": {
        this.backoff.reset();
        this.forgetSelection();
        this.mouseEncoder?.reset();
        this.clipboard.reset();
        this.applyProfile(this.attachment?.term());
        this.syncMouseTracking();
        this.paint();
        const session = this.attachment?.session;
        const text =
          session?.status === "restored"
            ? "restored from a previous server; no process"
            : session?.exit
              ? `exited: ${describe(session.exit)}`
              : "attached";
        this.status(text);
        this.step({ type: "frame.screen", session });
        if (session?.status === "exited") {
          this.step({ type: "frame.exited", exit: session.exit });
        }
        break;
      }
      case "resumed": {
        this.status("resumed");
        this.step({ type: "frame.resumed", session: this.attachment?.session });
        break;
      }
      case "output": {
        if (this.selected && this.attachment?.term()?.selected !== true) {
          this.unselected();
        }
        for (const write of this.clipboard.feed(action.bytes)) {
          if (write.toClipboard) {
            this.post({ type: "clipboard", mount: this.id, text: write.text });
          }
        }
        this.syncMouseTracking();
        this.paint();
        break;
      }
      case "resized": {
        if (
          this.reportViewport &&
          (action.cols !== this.viewport.cols ||
            action.rows !== this.viewport.rows)
        ) {
          this.sizeTakenByOtherClient = true;
        }
        this.paint();
        break;
      }
      case "exited": {
        this.syncMouseTracking();
        this.paint();
        this.status(`exited: ${describe(action.exit)}`);
        this.step({ type: "frame.exited", exit: action.exit });
        break;
      }
      case "gap": {
        this.clipboard.reset();
        this.forgetSelection();
        this.mouseEncoder?.reset();
        this.syncMouseTracking();
        this.status("resynchronising");
        break;
      }
      case "closed": {
        if (this.finalScreen) {
          break;
        }
        this.syncMouseTracking();
        this.status(`closed: ${action.reason}`);
        this.step({
          type: "frame.closed",
          reason: action.reason,
          message: action.message,
        });
        break;
      }
      case "error": {
        this.syncMouseTracking();
        this.status(`${action.error.code}: ${action.error.message}`);
        this.step({
          type: "frame.error",
          error: action.error,
          endsAttachment: this.attachment?.closed() === true,
        });
        break;
      }
    }
  }

  private localColors(): Profile {
    return this.reportViewport
      ? { fg: "#ffffff", bg: "#282c34", cursor: "#ffffff", ...this.profile }
      : this.profile;
  }

  private applyProfile(term: Terminal | undefined, previous?: Profile): void {
    if (!term) {
      return;
    }
    const colors = this.localColors();
    for (const [kind, field] of [
      ["foreground", "fg"],
      ["background", "bg"],
      ["cursor", "cursor"],
    ] as const) {
      const value = colors[field];
      if (value !== undefined && value !== previous?.[field]) {
        term.setColor(kind, Number.parseInt(value.slice(1), 16));
      }
    }
  }

  repaint(): void {
    this.fullNext = true;
    this.paint();
  }

  visibility(visible: boolean): void {
    if (this.visible === visible) {
      return;
    }
    this.visible = visible;
    if (visible) {
      this.repaint();
    }
  }

  painted(): void {
    if (!this.frameInFlight) {
      return;
    }
    this.frameInFlight = false;
    if (this.paintPending) {
      this.paint();
    }
  }

  private paint(): void {
    this.paintPending = true;
    const term = this.attachment?.term();
    if (!term || !this.visible || this.frameInFlight) {
      return;
    }
    const frame = this.renderFor(term.engine).takePackedFrame(term);
    this.paintPending = false;
    this.frameInFlight = true;
    this.post(
      { type: "frame", mount: this.id, frame },
      { transfer: frame.lines.map((row) => row.cells.data.buffer) }
    );
    if (this.selected && !term.selected) {
      this.unselected();
    }
  }

  select(message: Extract<ToWorker, { type: "select" }>): void {
    const { at, time } = message;
    const term = this.attachment?.term();
    if (!term) {
      if (message.action === "release") {
        this.post({
          type: "selection",
          mount: this.id,
          text: undefined,
          copy: message.copy,
        });
      }
      return;
    }
    this.gesture ??= new SelectionGesture(term.engine);
    const { gesture } = this;
    switch (message.action) {
      case "press": {
        this.claim();
        if (this.selected) {
          this.unselected();
        }
        term.select(gesture.press(term, at, time));
        break;
      }
      case "drag": {
        const selection = gesture.drag(term, at);
        if (selection) {
          term.select(selection);
        }
        break;
      }
      case "release": {
        gesture.release(term, at);
        const selection = term.selectionText();
        const text = selection === "" ? undefined : selection;
        this.selected = text !== undefined;
        this.post({
          type: "selection",
          mount: this.id,
          text,
          copy: message.copy,
        });
        break;
      }
    }
    this.paint();
  }

  private unselect(): void {
    const term = this.attachment?.term();
    if (term?.selected !== true) {
      return;
    }
    term.select(undefined);
    this.paint();
    if (this.selected) {
      this.unselected();
    }
  }

  private unselected(): void {
    this.selected = false;
    this.post({ type: "selection", mount: this.id, text: undefined });
  }

  private forgetSelection(term?: Terminal): void {
    this.gesture?.free(term);
    this.gesture = undefined;
    if (this.selected) {
      this.unselected();
    }
  }

  attach(session: string): void {
    this.step({ type: "page.attach", session, open: this.offerIfLive() });
    this.hub.reconnectIfEnded();
  }

  detach(): void {
    this.step({ type: "page.detach", live: this.hub.live() !== undefined });
  }

  dispose(): void {
    this.step({ type: "page.unmount" });
    this.render?.free();
    this.mouseEncoder?.free();
  }

  private setMouseTracking(tracking: MouseTracking): void {
    if (tracking === this.mouseTracking) {
      return;
    }
    this.mouseTracking = tracking;
    this.post({ type: "mouse", mount: this.id, tracking });
  }

  private syncMouseTracking(): void {
    const { attachment } = this;
    const term =
      !this.readOnly && attachment && !attachment.ended()
        ? attachment.term()
        : undefined;
    this.setMouseTracking(
      term ? this.mouseEncoderFor(term.engine).tracking(term) : "none"
    );
  }

  private cellSize(): { width: number; height: number } {
    return {
      width: this.viewport.cell_width ?? 1,
      height: this.viewport.cell_height ?? 1,
    };
  }

  private get writableLine(): Line | undefined {
    return this.snapshot.value === "attached" &&
      this.snapshot.described?.status === "running" &&
      !this.readOnly
      ? this.snapshot.line
      : undefined;
  }

  private inputUnavailable(): void {
    if (this.session !== undefined && !this.readOnly) {
      this.status("Input not sent: no writable session attached");
    }
  }

  private sendInput(
    bytes: Uint8Array,
    kind: "input" | "paste" | "motion" = "input"
  ): void {
    if (
      bytes.length === 0 ||
      this.readOnly ||
      this.attachment?.ended() === true
    ) {
      return;
    }
    if (kind !== "motion") {
      this.claim();
      this.backToLive();
      this.unselect();
    }
    const line = this.writableLine;
    if (!line) {
      if (kind !== "motion") {
        this.inputUnavailable();
      }
      return;
    }
    this.pendingInput = this.pendingInput.then(() =>
      this.deliver(line, bytes, kind === "paste")
    );
  }

  private async deliver(
    line: Line,
    bytes: Uint8Array,
    paste: boolean
  ): Promise<void> {
    if (this.writableLine !== line) {
      return;
    }
    try {
      if (!paste) {
        line.conn.send(FrameType.Input, line.channel, bytes);
        return;
      }
      const chunk = pasteChunkSize(line.conn.welcome.limits);
      let at = 0;
      while (at < bytes.length && this.writableLine === line) {
        let end = Math.min(at + chunk, bytes.length);
        while (((bytes[end] ?? 0) & 0xc0) === 0x80) {
          end--;
        }
        await line.conn.call("send", {
          session: line.session,
          data: base64(bytes.subarray(at, end)),
          paste: true,
        });
        at = end;
      }
    } catch (error) {
      if (this.writableLine === line) {
        this.status(String(error));
      }
    }
  }

  key(input: KeyInput): void {
    const term = this.attachment?.term();
    if (!term) {
      if (input.action !== "release") {
        this.inputUnavailable();
      }
      return;
    }
    const scroll = SCROLL_KEYS[input.code];
    if (
      scroll !== undefined &&
      input.shift &&
      !input.ctrl &&
      !input.alt &&
      !input.meta &&
      !term.alternate
    ) {
      if (input.action === "release") {
        return;
      }
      term.scroll(typeof scroll === "number" ? scroll * term.rows : scroll);
      this.paint();
      return;
    }
    this.sendInput(this.hub.keysFor(term.engine).encode(term, input));
  }

  mouse(input: MouseInput): void {
    const { attachment } = this;
    if (this.readOnly || !attachment || attachment.ended()) {
      return;
    }
    const term = attachment.term();
    if (!term) {
      return;
    }
    const bytes = this.mouseEncoderFor(term.engine).encode(
      term,
      input,
      this.cellSize()
    );
    this.sendInput(bytes, input.action === "press" ? "input" : "motion");
  }

  wheel(message: Extract<ToWorker, { type: "wheel" }>): void {
    const term = this.attachment?.term();
    const { rows, cols = 0 } = message;
    if (!term || (rows === 0 && cols === 0)) {
      return;
    }
    const tracking = this.mouseTracking !== "none";
    if (tracking && message.shift !== true) {
      const mouse = this.mouseEncoderFor(term.engine);
      const at = message.at ?? { x: 0, y: 0 };
      const chunks: Uint8Array[] = [];
      const pushSteps = (
        count: number,
        negative: MouseButton,
        positive: MouseButton
      ) => {
        if (count === 0) {
          return;
        }
        const one = mouse.encode(
          term,
          {
            action: "press",
            button: count < 0 ? negative : positive,
            x: at.x,
            y: at.y,
            shift: false,
            ctrl: message.ctrl ?? false,
            alt: message.alt ?? false,
            anyButtonPressed: false,
          },
          this.cellSize()
        );
        if (one.length === 0) {
          return;
        }
        for (let i = 0; i < Math.abs(count); i++) {
          chunks.push(one);
        }
      };
      pushSteps(rows, "four", "five");
      pushSteps(cols, "six", "seven");
      if (chunks.length > 0) {
        this.sendInput(concatBytes(chunks));
      }
      return;
    }
    if (rows === 0) {
      return;
    }
    this.claim();
    if (!term.alternate) {
      term.scroll(rows);
      this.paint();
      return;
    }
    if (tracking || !term.mode(ALTERNATE_SCROLL_MODE)) {
      return;
    }
    const code = rows < 0 ? "ArrowUp" : "ArrowDown";
    const arrow = this.hub.keysFor(term.engine).encode(term, {
      code,
      key: code,
      action: "press",
      shift: false,
      ctrl: false,
      alt: false,
      meta: false,
    });
    const bytes = new Uint8Array(arrow.length * Math.abs(rows));
    for (let i = 0; i < Math.abs(rows); i++) {
      bytes.set(arrow, i * arrow.length);
    }
    this.sendInput(bytes);
  }

  view(rows: number | "live"): void {
    const term = this.attachment?.term();
    if (!term || term.alternate) {
      return;
    }
    if (rows === "live") {
      this.backToLive();
    } else if (rows !== 0) {
      term.scroll(rows);
      this.paint();
    }
  }

  private backToLive(): void {
    const term = this.attachment?.term();
    if (!term) {
      return;
    }
    const { total, offset, len } = term.scrollbar;
    if (offset + len >= total) {
      return;
    }
    term.scroll("bottom");
    this.paint();
  }

  text(text: string, kind: "text" | "paste"): void {
    this.sendInput(
      new TextEncoder().encode(text),
      kind === "paste" ? "paste" : "input"
    );
  }

  setViewport(size: Size, profile: Profile, active: boolean): void {
    const previous = this.localColors();
    this.viewport = size;
    this.profile = profile;
    this.reportViewport = active && !this.readOnly;
    const { attachment } = this;
    if (!attachment || attachment.ended()) {
      return;
    }
    this.applyProfile(attachment.term(), previous);
    this.paint();
    if (this.reportViewport) {
      this.report();
    }
  }

  private report(): void {
    const line = lineOf(this.snapshot);
    if (!line) {
      return;
    }
    this.sizeTakenByOtherClient = false;
    line.conn.sendJson(FrameType.Viewport, line.channel, {
      ...this.viewport,
      profile: this.profile,
    });
  }

  private claim(): void {
    const { attachment } = this;
    if (
      this.sizeTakenByOtherClient &&
      this.reportViewport &&
      attachment &&
      !attachment.ended()
    ) {
      this.report();
    }
  }

  focus(focused: boolean): void {
    if (this.focused === focused) {
      return;
    }
    this.focused = focused;
    if (focused) {
      this.recheck();
    }
  }

  sessionUpdated(id: string, attentionChanged: boolean): void {
    if (id !== this.session) {
      return;
    }
    this.summarySinceAttach = true;
    if (attentionChanged) {
      this.recheck();
    }
  }

  private recheck(): void {
    const session =
      this.session === undefined ? undefined : this.hub.session(this.session);
    if (session) {
      this.considerAck(session);
    }
  }

  considerAck(session: Session): void {
    const { snapshot } = this;
    if (
      !this.ackOnFocus ||
      !this.focused ||
      (snapshot.value !== "attached" && snapshot.value !== "exited") ||
      snapshot.line.session !== session.id ||
      !session.attention ||
      !ACKABLE_ATTENTION_STATES.has(session.attention.state)
    ) {
      return;
    }
    const { conn, attachment } = snapshot.line;
    if (conn !== this.hub.live() || !attachment.term()) {
      return;
    }
    if (this.pendingAck) {
      this.pendingAck.recheck = true;
      return;
    }
    void this.ack(conn, session.id);
  }

  private async ack(conn: Connection, session: string): Promise<void> {
    const pending = { recheck: false };
    this.pendingAck = pending;
    try {
      await conn.call("ack", { session });
    } catch {
      pending.recheck = false;
    }
    if (this.pendingAck !== pending) {
      return;
    }
    this.pendingAck = undefined;
    if (pending.recheck) {
      this.recheck();
    }
  }
}

function describe(exit: Exit): string {
  return "code" in exit ? `code ${exit.code}` : `signal ${exit.signal}`;
}

/** Serves a page's `connect` on `port`: the worker module the page starts
 * calls `runWorker(self)`. */
export function runWorker(port: WorkerPort): void {
  const hub = new Hub((message, options) => {
    port.postMessage(message, options);
  });
  port.onmessage = (e) => {
    const message = e.data;
    switch (message.type) {
      case "init": {
        void hub.init(message);
        return;
      }
      case "reconnect": {
        hub.reconnect();
        return;
      }
      case "url":
      case "wasm": {
        hub.answerUrl(message);
        return;
      }
      case "shouldReconnect": {
        hub.answerReconnect(message.id, message.retry);
        return;
      }
      case "request": {
        void hub.request(message.id, message.method, message.params);
        return;
      }
      case "cancel": {
        hub.cancel(message.id);
        return;
      }
      case "mount": {
        const { type: _, mount, ...init } = message;
        hub.mount(mount, init);
        return;
      }
      case "unmount": {
        hub.unmount(message.mount);
        return;
      }
      default: {
        break;
      }
    }
    const mount = hub.mounts.get(message.mount);
    if (!mount) {
      return;
    }
    switch (message.type) {
      case "attach": {
        mount.attach(message.session);
        break;
      }
      case "detach": {
        mount.detach();
        break;
      }
      case "key": {
        mount.key(message.input);
        break;
      }
      case "paste":
      case "text": {
        mount.text(message.text, message.type);
        break;
      }
      case "select": {
        mount.select(message);
        break;
      }
      case "mouse": {
        mount.mouse(message.input);
        break;
      }
      case "wheel": {
        mount.wheel(message);
        break;
      }
      case "view": {
        mount.view(message.rows);
        break;
      }
      case "viewport": {
        mount.setViewport(message.size, message.profile, message.active);
        break;
      }
      case "focus": {
        mount.focus(message.focused);
        break;
      }
      case "visibility": {
        mount.visibility(message.visible);
        break;
      }
      case "painted": {
        mount.painted();
        break;
      }
      case "repaint": {
        mount.repaint();
        break;
      }
    }
  };
}

function concatBytes(chunks: readonly Uint8Array[]): Uint8Array {
  let total = 0;
  for (const chunk of chunks) {
    total += chunk.length;
  }
  const out = new Uint8Array(total);
  let at = 0;
  for (const chunk of chunks) {
    out.set(chunk, at);
    at += chunk.length;
  }
  return out;
}

function base64(bytes: Uint8Array): string {
  let binary = "";
  for (let at = 0; at < bytes.length; at += 0x80_00) {
    binary += String.fromCodePoint(...bytes.subarray(at, at + 0x80_00));
  }
  return btoa(binary);
}

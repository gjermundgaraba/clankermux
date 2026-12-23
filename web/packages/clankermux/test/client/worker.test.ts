import { readFileSync } from "node:fs";
import { setImmediate } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { afterEach, beforeAll, beforeEach, expect, test, vi } from "vitest";

import browser from "../../../../../spec/V2/browser.json";
import type { ToMount } from "../../src/client/mount.ts";
import { runWorker } from "../../src/client/worker.ts";
import type { Link, ToPage, ToWorker } from "../../src/client/worker.ts";
import { ENGINE, Engine, RenderState } from "../../src/engine/index.ts";
import type { KeyInput, PackedFrame } from "../../src/engine/index.ts";
import { PACKED_STRIDE, packedText } from "../../src/engine/render.ts";
import { FrameType, encodeFrame } from "../../src/proto/index.ts";
import type { Session } from "../../src/proto/index.ts";
import {
  alternateEngine,
  output,
  session,
  wasmWithEngine,
  welcome,
} from "./bodies.ts";
import { FakeSocket, socket, stubWebSocket } from "./fake-socket.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
const wasm = readFileSync(`${here}../../ghostty-vt.wasm`);
const ALT_ENGINE = alternateEngine();
const altWasm = wasmWithEngine(wasm, ALT_ENGINE);
let engine: Engine;
beforeAll(async () => {
  engine = await Engine.load(wasm);
});

function startSnapshot(
  server: FakeSocket,
  channel: number,
  s: Session,
  text: string,
  cursor?: number
): Uint8Array {
  const source = engine.terminalNew(10, 3);
  if (cursor !== undefined) {
    source.setColor("cursor", cursor);
  }
  source.write(new TextEncoder().encode(text));
  const bytes = source.snapshot();
  source.free();
  server.push(FrameType.Attached, channel, {
    offset: s.offset,
    marker: s.marker,
    cols: 10,
    rows: 3,
    session: s,
    snapshot_bytes: bytes.length,
  });
  return bytes;
}

function bootstrap(
  server: FakeSocket,
  channel: number,
  s: Session,
  text = "hello",
  cursor?: number
): void {
  const bytes = startSnapshot(server, channel, s, text, cursor);
  server.pushRaw(encodeFrame(FrameType.Snapshot, channel, bytes));
  server.pushRaw(
    encodeFrame(FrameType.SnapshotReady, channel, new Uint8Array())
  );
  server.pushRaw(encodeFrame(FrameType.SnapshotEnd, channel, new Uint8Array()));
}

type Message<T extends ToPage["type"]> = Extract<ToPage, { type: T }>;

function run(autoPaint = true) {
  const posted: ToPage[] = [];
  const port = {
    postMessage: (message: ToPage, options?: StructuredSerializeOptions) => {
      posted.push(structuredClone(message, options));
      if (autoPaint && message.type === "frame") {
        port.onmessage?.({
          data: { type: "painted", mount: message.mount },
        } as MessageEvent<ToWorker>);
      }
    },
    onmessage: null as ((e: MessageEvent<ToWorker>) => void) | null,
  };
  runWorker(port);
  const send = (message: ToWorker) => {
    port.onmessage!({ data: message } as MessageEvent<ToWorker>);
  };
  return { posted, send };
}

async function start(
  autoPaint = true,
  init: {
    url?: string | undefined;
    wasm?: string | undefined;
    shouldReconnect?: boolean;
  } = {}
) {
  const { posted, send } = run(autoPaint);
  const url = "url" in init ? init.url : "wss://127.0.0.1:7438/";
  const wasmUrl = "wasm" in init ? init.wasm : "ghostty-vt.wasm";
  send({
    type: "init",
    wasm: wasmUrl,
    url,
    client: undefined,
    ...(init.shouldReconnect !== undefined && {
      shouldReconnect: init.shouldReconnect,
    }),
  });
  await vi.waitFor(
    () => {
      expect(posted).toContainEqual({ type: "ready" });
    },
    { timeout: 5000 }
  );
  let nextId = 100;
  const of = <T extends ToPage["type"]>(type: T) =>
    posted.filter((m): m is Message<T> => m.type === type);
  return {
    send,
    posted,
    of,
    connectionLinks: () => of("connection").map((m) => m.link),
    mount(
      mount: number,
      sessionId?: string,
      extra: {
        active?: boolean;
        visible?: boolean;
        readOnly?: boolean;
        ackOnFocus?: boolean;
      } = {}
    ) {
      send({
        type: "mount",
        mount,
        session: sessionId,
        viewport: { cols: 80, rows: 24 },
        profile: {},
        active: extra.active ?? true,
        visible: extra.visible ?? true,
        readOnly: extra.readOnly ?? false,
        ackOnFocus: extra.ackOnFocus ?? false,
      });
    },
    to(mount: number, message: ToMount) {
      send({ ...message, mount });
    },
    request(method: string, params: unknown) {
      const id = nextId++;
      send({ type: "request", id, method, params });
      return {
        id,
        reply: async () => {
          let found: Message<"reply"> | undefined;
          await vi.waitFor(() => {
            found = of("reply").find((m) => m.id === id);
            expect(found).toBeDefined();
          });
          return found!;
        },
      };
    },
    scrollbar: (mount = 1) =>
      of("frame").findLast((m) => m.mount === mount)?.frame.scrollbar,
    links: (mount = 1) =>
      of("link").flatMap((m) => (m.mount === mount ? [m.link] : [])),
    screens: (mount = 1) =>
      of("status").flatMap((m) => (m.mount === mount ? [m.text] : [])),
    selections: (mount = 1) => of("selection").filter((m) => m.mount === mount),
    events: () => of("event").map((m) => m.event),
    sessions: () => of("sessions").at(-1)?.sessions,
  };
}

function channelInputs(server: FakeSocket) {
  return server.sent
    .filter((f) => f.header.type === FrameType.Input)
    .map((f) => [f.header.channel, new TextDecoder().decode(f.payload)]);
}

function key(code: string, extra: Partial<KeyInput> = {}): KeyInput {
  return {
    code,
    key: code,
    action: "press",
    shift: false,
    ctrl: false,
    alt: false,
    meta: false,
    ...extra,
  };
}

beforeEach(() => {
  stubWebSocket();
  vi.stubGlobal("fetch", async () => ({
    ok: true,
    arrayBuffer: async () => wasm,
  }));
});

afterEach(() => {
  vi.unstubAllGlobals();
});

test("a request goes as the protocol request of the same name, and its result or error comes back by id", async () => {
  const worker = await start();
  const server = await socket(0);
  await server.serve();

  const create = worker.request("create", {
    argv: ["/bin/cat"],
    on_exit: "keep",
  });
  const asked = await server.request("create");
  expect(asked.params).toEqual({ argv: ["/bin/cat"], on_exit: "keep" });
  server.push(FrameType.Reply, 0, { id: asked.id, result: session("a") });
  expect(await create.reply()).toEqual({
    type: "reply",
    id: create.id,
    result: session("a"),
  });

  const end = worker.request("end", { session: "a" });
  const ended = await server.request("end", asked.id);
  server.push(FrameType.Error, 0, {
    id: ended.id,
    code: "not_running",
    message: "session is not running",
  });
  expect((await end.reply()).error).toEqual({
    kind: "server",
    message: "not_running: session is not running",
    server: {
      id: ended.id,
      code: "not_running",
      message: "session is not running",
    },
  });
});

test("a request with no connection fails without asking the server", async () => {
  const worker = await start();
  const request = worker.request("inspect", { session: "s" });
  expect((await request.reply()).error).toEqual({
    kind: "closed",
    message: "not connected",
  });
  const server = await socket(0);
  await server.serve();
  expect(server.bodies(FrameType.Request).map((r) => r.body.method)).toEqual([
    "subscribe",
  ]);
});

test("a wait cancelled by the page is cancelled on the server by its own request id, and rejects with cancelled", async () => {
  const worker = await start();
  const server = await socket(0);
  await server.serve();
  const wait = worker.request("wait", {
    session: "s",
    until: { exited: true },
  });
  const waiting = await server.request("wait");
  expect(waiting.params).toEqual({ session: "s", until: { exited: true } });

  worker.send({ type: "cancel", id: wait.id });
  const cancel = await server.request("cancel");
  expect(cancel.params).toEqual({ id: waiting.id });
  server.push(FrameType.Error, 0, {
    id: waiting.id,
    code: "cancelled",
    message: "cancelled",
  });
  server.push(FrameType.Reply, 0, {
    id: cancel.id,
    result: { cancelled: true },
  });
  expect((await wait.reply()).error?.server?.code).toBe("cancelled");

  worker.send({ type: "cancel", id: wait.id });
  await new Promise((resolve) => {
    setTimeout(resolve, 20);
  });
  expect(
    server.bodies(FrameType.Request).filter((r) => r.body.method === "cancel")
  ).toHaveLength(1);
});

test("two terminals share the one connection, each with its own channel, screen and input", async () => {
  const worker = await start();
  worker.mount(1, "s");
  worker.mount(2, "t");
  const server = await socket(0);
  await server.serve([session("s"), session("t")]);
  const s = await server.opened("s");
  const t = await server.opened("t");
  expect(s).not.toBe(t);
  bootstrap(server, s, session("s"), "left");
  bootstrap(server, t, session("t"), "right");
  await vi.waitFor(() => {
    expect(worker.links(1).at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
    expect(worker.links(2).at(-1)).toEqual({
      state: "connected",
      session: session("t"),
    });
  });

  server.pushRaw(encodeFrame(FrameType.Output, t, output(0, "\r\nmore")));
  await vi.waitFor(() => {
    expect(worker.scrollbar(2)).toEqual({ total: 3, offset: 0, len: 3 });
  });
  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  worker.to(2, { type: "key", input: key("KeyB", { key: "b" }) });
  await vi.waitFor(() => {
    expect(
      server.sent
        .filter((f) => f.header.type === FrameType.Input)
        .map((f) => [f.header.channel, new TextDecoder().decode(f.payload)])
    ).toEqual([
      [s, "a"],
      [t, "b"],
    ]);
  });
  expect(FakeSocket.all).toHaveLength(1);

  worker.send({ type: "unmount", mount: 1 });
  await vi.waitFor(() => {
    expect(
      server.sent.some(
        (f) => f.header.type === FrameType.Close && f.header.channel === s
      )
    ).toBe(true);
  });
  server.push(FrameType.Exited, t, { seq: 1, offset: 6, exit: { code: 0 } });
  await vi.waitFor(() => {
    expect(worker.links(2).at(-1)).toEqual({
      state: "ended",
      reason: "exited",
      exit: { code: 0 },
      retry: false,
    });
  });
  expect(worker.links(1).at(-1)).toEqual({
    state: "connected",
    session: session("s"),
  });
});

test("a terminal mounted later sees the connection as it is, up or retrying, and connects again one that ended for good", async () => {
  const worker = await start();
  worker.mount(1);
  const first = await socket(0);
  await vi.waitFor(() => {
    expect(first.bodies(FrameType.Hello)).toHaveLength(1);
  });
  first.close();
  await vi.waitFor(() => {
    expect(worker.links(1).at(-1)).toEqual({ state: "connecting", attempt: 2 });
  });
  worker.mount(2);
  expect(worker.links(2)).toEqual([{ state: "connecting", attempt: 2 }]);

  await (await socket(1)).serve([session("s")]);
  await vi.waitFor(() => {
    expect(worker.links(1).at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });

  FakeSocket.all[1]!.close();
  await vi.waitFor(() => {
    expect(worker.links(1).at(-1)).toEqual({
      state: "ended",
      reason: "closed",
      retry: true,
    });
  });
  worker.mount(5);
  expect(worker.links(5)).toEqual([{ state: "connecting", attempt: 1 }]);
  await (await socket(2)).serve([session("s")]);
  await vi.waitFor(() => {
    expect(worker.links(5).at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
  worker.mount(3, "s");
  const channel = await FakeSocket.all[2]!.opened("s");
  bootstrap(FakeSocket.all[2]!, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.links(3)).toEqual([
      { state: "connected", session: session("s") },
    ]);
  });

  FakeSocket.all[2]!.push(FrameType.Error, 0, {
    code: "protocol_error",
    message: "bad frame",
  });
  const refused = {
    state: "ended",
    reason: "error",
    code: "protocol_error",
    message: "bad frame",
    retry: false,
  };
  await vi.waitFor(() => {
    expect(worker.links(1).at(-1)).toEqual(refused);
  });
  expect(worker.links(3).at(-1)).toEqual(refused);
  worker.mount(4);
  expect(worker.links(4)).toEqual([{ state: "connecting", attempt: 1 }]);
  expect(worker.links(1).at(-1)).toEqual({ state: "connecting", attempt: 1 });
  await (await socket(3)).serve();
  await vi.waitFor(() => {
    expect(worker.links(4).at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
});

test("a session-scoped terminal opens without discovery and keeps the final screen after removal", async () => {
  const worker = await start();
  worker.mount(1, "selected");
  const server = await socket(0);
  await server.welcome("i", ENGINE, ["session-scoped"]);
  const channel = await server.opened("selected");
  expect(server.bodies(FrameType.Request)).toEqual([]);
  bootstrap(server, channel, session("selected"));
  server.push(FrameType.Exited, channel, {
    seq: 1,
    offset: 0,
    exit: { code: 7 },
  });
  server.push(FrameType.Closed, channel, { reason: "removed" });
  server.close();
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "ended",
      reason: "exited",
      exit: { code: 7 },
      retry: false,
    });
  });
});

test("an attach while the connection is still subscribing opens the session once, when it is up", async () => {
  const worker = await start();
  worker.mount(1);
  const server = await socket(0);
  await server.welcome();
  const subscribe = await server.request("subscribe");
  worker.to(1, { type: "attach", session: "s" });
  await new Promise((resolve) => {
    setTimeout(resolve, 20);
  });
  expect(server.bodies(FrameType.Open)).toEqual([]);
  server.push(FrameType.Reply, 0, {
    id: subscribe.id,
    result: { sessions: [session("s")], oldest: 1, latest: 0 },
  });
  await server.opened("s");
  await new Promise((resolve) => {
    setTimeout(resolve, 20);
  });
  expect(server.bodies(FrameType.Open)).toHaveLength(1);
});

test("the connection's own link reaches the page: connecting, connected, a loss, connecting again", async () => {
  const worker = await start();
  const server = await socket(0);
  await server.serve();
  const connection = () =>
    worker.posted.flatMap((m) => (m.type === "connection" ? [m.link] : []));
  await vi.waitFor(() => {
    expect(connection()).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      { state: "connected", session: undefined },
    ]);
  });
  server.close();
  await vi.waitFor(() => {
    expect(connection().slice(2)).toEqual<Link[]>([
      { state: "ended", reason: "closed", retry: true },
      { state: "connecting", attempt: 1 },
    ]);
  });
});

test("after a reconnect each terminal resumes its stream and the events missed meanwhile are replayed", async () => {
  const worker = await start();
  worker.mount(1, "s");
  worker.mount(2, "t");
  const server = await socket(0);
  await server.serve([session("s"), session("t")], { latest: 5 });
  bootstrap(server, await server.opened("s"), session("s"), "one");
  bootstrap(server, await server.opened("t"), session("t"), "two");
  await vi.waitFor(() => {
    expect(worker.links(2).at(-1)?.state).toBe("connected");
  });
  const bell = { seq: 6, event: "bell", id: "s" };
  server.push(FrameType.Event, 0, bell);
  await vi.waitFor(() => {
    expect(worker.events()).toEqual([bell]);
  });

  server.close();
  const next = await socket(1);
  const replayed = { seq: 7, event: "bell", id: "t" };
  const done = next.serve([session("s"), session("t")], { latest: 7 });
  const subscribe = await next.request("subscribe");
  expect(subscribe.params).toEqual({ after: 6, incarnation: "i" });
  await done;
  next.push(FrameType.Event, 0, replayed);
  await vi.waitFor(() => {
    expect(worker.events()).toEqual([bell, replayed]);
  });
  expect(next.bodies(FrameType.Request).map((r) => r.body.method)).toEqual([
    "subscribe",
  ]);

  for (const [mount, id] of [
    [1, "s"],
    [2, "t"],
  ] as const) {
    const channel = await next.opened(id);
    expect(
      next.bodies(FrameType.Open).find((o) => o.channel === channel)?.body
        .resume
    ).toEqual({
      incarnation: "i",
      offset: 0,
      marker: 0,
    });
    next.push(FrameType.Attached, channel, {
      offset: 0,
      marker: 0,
      cols: 10,
      rows: 3,
      session: session(id),
    });
    await vi.waitFor(() => {
      expect(worker.links(mount).slice(-3)).toEqual<Link[]>([
        { state: "ended", reason: "closed", retry: true },
        { state: "connecting", attempt: 1 },
        { state: "connected", session: session(id) },
      ]);
    });
    expect(worker.screens(mount).at(-1)).toBe("resumed");
  }
});

test("after a restart the events cannot be replayed: the gap is posted and the sessions paged again", async () => {
  const worker = await start();
  const server = await socket(0);
  await server.serve([session("s"), session("t")], { latest: 3 });
  await vi.waitFor(() => {
    expect(worker.sessions()).toEqual([session("s"), session("t")]);
  });
  server.close();
  const next = await socket(1);
  await next.serve([session("t", { status: "restored" })], {
    incarnation: "j",
    latest: 2,
    gap: true,
  });
  await vi.waitFor(() => {
    expect(worker.posted).toContainEqual({ type: "gap", incarnation: "j" });
  });
  expect(worker.sessions()).toEqual([session("t", { status: "restored" })]);
  expect(next.bodies(FrameType.Request).at(0)?.body.params).toEqual({
    after: 3,
    incarnation: "i",
  });

  next.close();
  const third = await socket(2);
  void third.serve([], { incarnation: "j", latest: 2 });
  expect((await third.request("subscribe")).params).toEqual({
    after: 2,
    incarnation: "j",
  });
});

test.each(["initial", "gap"])(
  "a disconnect during %s paging retries the session refresh without repeating events",
  async (refresh) => {
    const worker = await start();
    if (refresh === "gap") {
      await (await socket(0)).serve([session("old")]);
      await vi.waitFor(() => {
        expect(worker.sessions()).toEqual([session("old")]);
      });
      worker.send({ type: "reconnect" });
    }
    const index = refresh === "gap" ? 1 : 0;
    const interrupted = await socket(index);
    await interrupted.welcome("j");
    const subscribe = await interrupted.request("subscribe");
    interrupted.push(FrameType.Reply, 0, {
      id: subscribe.id,
      result: {
        oldest: 1,
        latest: 2,
        ...(refresh === "gap"
          ? { gap: true }
          : { sessions: [session("a")], next: "a" }),
      },
    });
    await interrupted.request("list");
    const bell = { seq: 3, event: "bell", id: "a" };
    interrupted.push(FrameType.Event, 0, bell);
    interrupted.close();
    const retry = await socket(index + 1);
    await retry.serve([], { incarnation: "j", latest: 3 });
    expect((await retry.request("subscribe")).params).toEqual({
      after: 3,
      incarnation: "j",
    });
    const list = await retry.request("list");
    expect(list.params).toEqual({});
    const sessions = [session("b"), session("c")];
    retry.push(FrameType.Reply, 0, { id: list.id, result: { sessions } });
    await vi.waitFor(() => {
      expect(worker.connectionLinks().at(-1)?.state).toBe("connected");
    });
    expect(worker.sessions()).toEqual(sessions);
    expect(worker.events()).toEqual([bell]);
    expect(worker.of("gap")).toEqual(
      refresh === "gap" ? [{ type: "gap", incarnation: "j" }] : []
    );
  }
);

function ackRequests(server: FakeSocket) {
  return server
    .bodies(FrameType.Request)
    .filter((r) => r.body.method === "ack");
}

function requestMethods(server: FakeSocket) {
  return server.bodies(FrameType.Request).map((r) => r.body.method);
}

async function settleAck(server: FakeSocket, id: number, recordIds: string[]) {
  server.push(FrameType.Reply, 0, { id, result: { record_ids: recordIds } });
  await setImmediate();
}

function doneReport(seq: number) {
  return {
    seq,
    event: "program_status_changed",
    id: "s",
    reason: "report",
    record: {
      id: "",
      state: "done",
      seen: false,
      updated_at: "2026-01-01T00:00:00Z",
    },
  };
}

test("ack on focus waits for fresh attention, even when the same record is reported again", async () => {
  const worker = await start();
  worker.mount(1, "s", { ackOnFocus: true });
  const server = await socket(0);
  const done = session("s", { attention: { state: "done", record: "" } });
  await server.serve([done], { latest: 1 });
  bootstrap(server, await server.opened("s"), done);
  const change = (seq: number, current: Session) => {
    server.push(FrameType.Event, 0, {
      seq,
      event: "session_changed",
      session: current,
    });
  };

  change(2, session("s"));
  worker.to(1, { type: "focus", focused: true });
  expect(ackRequests(server)).toEqual([]);
  change(3, done);
  const first = await server.request("ack");
  await settleAck(server, first.id, []);
  expect(ackRequests(server)).toEqual([
    {
      channel: 0,
      body: { id: first.id, method: "ack", params: { session: "s" } },
    },
  ]);

  change(4, done);
  worker.to(1, { type: "focus", focused: true });
  expect(ackRequests(server)).toHaveLength(1);
  server.push(FrameType.Event, 0, doneReport(5));
  const second = await server.request("ack", first.id);
  server.push(FrameType.Event, 0, doneReport(5));
  change(6, { ...done, label: "new" });
  const unrelated = doneReport(7);
  unrelated.record.id = "other";
  server.push(FrameType.Event, 0, unrelated);
  worker.to(1, { type: "focus", focused: true });
  await settleAck(server, second.id, [""]);
  expect(ackRequests(server)).toHaveLength(2);

  change(8, session("s"));
  change(9, done);
  const third = await server.request("ack", second.id);
  server.push(FrameType.Event, 0, doneReport(10));
  server.push(FrameType.Event, 0, doneReport(11));
  expect(ackRequests(server)).toHaveLength(3);
  await settleAck(server, third.id, [""]);
  const fourth = await server.request("ack", third.id);
  await settleAck(server, fourth.id, []);
  expect(ackRequests(server)).toHaveLength(4);
  expect(worker.sessions()).toEqual([done]);

  change(12, session("s", { attention: { state: "done", record: "other" } }));
  const fifth = await server.request("ack", fourth.id);
  change(13, done);
  change(14, session("s", { attention: { state: "blocked", record: "q" } }));
  await settleAck(server, fifth.id, []);
  expect(ackRequests(server)).toHaveLength(5);
});

test("ack on focus: only when the page opted in, the terminal has the focus and its session wants the user with done or error", async () => {
  const worker = await start();
  worker.mount(1, "s", { ackOnFocus: true });
  worker.mount(2, "t");
  const server = await socket(0);
  const done = session("s", { attention: { state: "done", record: "" } });
  const t = { ...done, id: "t" };
  await server.serve([done, t], { latest: 1 });
  bootstrap(server, await server.opened("s"), done);
  bootstrap(server, await server.opened("t"), t);
  await vi.waitFor(() => {
    expect(worker.links(2).at(-1)?.state).toBe("connected");
  });
  const ackParams = () => ackRequests(server).map((r) => r.body.params);

  worker.to(2, { type: "focus", focused: true });
  await setImmediate();
  expect(ackParams()).toEqual([]);
  worker.to(1, { type: "focus", focused: true });
  await vi.waitFor(() => {
    expect(ackParams()).toEqual([{ session: "s" }]);
  });
  server.push(FrameType.Event, 0, {
    seq: 2,
    event: "session_changed",
    session: done,
  });
  await setImmediate();
  expect(ackParams()).toHaveLength(1);
  const first = await server.request("ack");
  server.push(FrameType.Event, 0, {
    seq: 3,
    event: "session_changed",
    session: session("s", { attention: { state: "error", record: "" } }),
  });
  expect(ackParams()).toHaveLength(1);
  await settleAck(server, first.id, [""]);
  expect(ackParams()).toEqual([{ session: "s" }, { session: "s" }]);

  const second = await server.request("ack", first.id);
  server.push(FrameType.Event, 0, {
    seq: 4,
    event: "session_changed",
    session: session("s", { attention: { state: "done", record: "other" } }),
  });
  worker.to(1, { type: "focus", focused: false });
  await settleAck(server, second.id, [""]);
  server.push(FrameType.Event, 0, {
    seq: 5,
    event: "session_changed",
    session: done,
  });
  await setImmediate();
  expect(ackParams()).toHaveLength(2);

  server.close();
  worker.to(1, { type: "focus", focused: true });
  const next = await socket(1);
  await next.serve([], { latest: 6 });
  const channel = await next.opened("s");
  next.push(FrameType.Event, 0, doneReport(6));
  expect(worker.events().at(-1)).toEqual(doneReport(6));
  expect(requestMethods(next)).toEqual(["subscribe"]);
  next.push(FrameType.Attached, channel, {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: done,
  });
  expect((await next.request("ack")).params).toEqual({ session: "s" });
});

test.each(["blocked", "refused", "blurred"])(
  "ack on focus waits for the terminal to reopen: %s",
  async (outcome) => {
    const worker = await start();
    worker.mount(1, "s", { ackOnFocus: true });
    const server = await socket(0);
    const initial = session("s");
    await server.serve([initial], { latest: 1 });
    bootstrap(server, await server.opened("s"), initial);
    worker.to(1, { type: "focus", focused: true });
    server.close();

    const next = await socket(1);
    await next.serve([], { latest: 2 });
    const channel = await next.opened("s");
    const done = session("s", { attention: { state: "done", record: "" } });
    next.push(FrameType.Event, 0, {
      seq: 2,
      event: "session_changed",
      session: done,
    });
    worker.to(1, { type: "focus", focused: false });
    if (outcome !== "blurred") {
      worker.to(1, { type: "focus", focused: true });
    }
    if (outcome === "refused") {
      next.push(FrameType.Error, channel, {
        code: "no_such_session",
        message: "gone",
      });
      expect(worker.links().at(-1)).toMatchObject({
        state: "ended",
        reason: "no_such_session",
        retry: false,
      });
    } else {
      next.push(FrameType.Attached, channel, {
        offset: 0,
        marker: 0,
        cols: 10,
        rows: 3,
        session:
          outcome === "blocked"
            ? session("s", { attention: { state: "blocked", record: "q" } })
            : done,
      });
    }
    await setImmediate();
    expect(requestMethods(next)).toEqual(["subscribe"]);
  }
);

test("ack on focus drops a queued check on denial but accepts a later report", async () => {
  const worker = await start();
  worker.mount(1, "s", { ackOnFocus: true });
  const server = await socket(0);
  const done = session("s", { attention: { state: "done", record: "" } });
  await server.serve([done]);
  bootstrap(server, await server.opened("s"), done);
  worker.to(1, { type: "focus", focused: true });
  const first = await server.request("ack");
  server.push(FrameType.Event, 0, doneReport(1));
  server.push(FrameType.Error, 0, {
    id: first.id,
    code: "read_only",
    message: "operation not allowed on this connection",
  });
  await setImmediate();
  expect(ackRequests(server)).toHaveLength(1);
  server.push(FrameType.Event, 0, doneReport(2));
  expect(ackRequests(server)).toHaveLength(2);
});

test("ack on focus starts at a decoded screen without waiting for paint and still works after exit", async () => {
  const worker = await start(false);
  worker.mount(1, "s", { ackOnFocus: true });
  const server = await socket(0);
  const done = session("s", { attention: { state: "done", record: "" } });
  await server.serve([done]);
  const channel = await server.opened("s");
  worker.to(1, { type: "focus", focused: true });
  server.push(FrameType.Event, 0, {
    seq: 1,
    event: "session_changed",
    session: session("s", { attention: { state: "blocked", record: "q" } }),
  });
  const bytes = startSnapshot(server, channel, done, "final");
  expect(requestMethods(server)).toEqual(["subscribe"]);
  server.pushRaw(encodeFrame(FrameType.Snapshot, channel, bytes));
  const first = await server.request("ack");
  expect(first.params).toEqual({ session: "s" });
  server.pushRaw(
    encodeFrame(FrameType.SnapshotReady, channel, new Uint8Array())
  );
  server.pushRaw(encodeFrame(FrameType.SnapshotEnd, channel, new Uint8Array()));
  await settleAck(server, first.id, []);
  worker.to(1, { type: "focus", focused: false });
  server.push(FrameType.Event, 0, {
    seq: 2,
    event: "session_exited",
    session: { ...done, status: "exited", exit: { code: 0 } },
  });
  server.push(FrameType.Exited, channel, {
    seq: 1,
    offset: 0,
    exit: { code: 0 },
  });
  worker.to(1, { type: "focus", focused: true });
  expect((await server.request("ack", first.id)).params).toEqual({
    session: "s",
  });
});

test.each(["done", "blocked", "removed"] as const)(
  "ack on focus uses the last session update during snapshot decode: %s",
  async (update) => {
    const worker = await start();
    worker.mount(1, "s", { ackOnFocus: true });
    const server = await socket(0);
    const done = session("s", { attention: { state: "done", record: "" } });
    const blocked = session("s", {
      attention: { state: "blocked", record: "q" },
    });
    const latest = update === "done" ? done : blocked;
    const attached = update === "done" ? blocked : done;
    await server.serve(update === "removed" ? [] : [latest]);
    const channel = await server.opened("s");
    const bytes = startSnapshot(server, channel, attached, "snapshot");
    worker.to(1, { type: "focus", focused: true });
    server.push(
      FrameType.Event,
      0,
      update === "removed"
        ? { seq: 1, event: "session_removed", id: "s" }
        : { seq: 1, event: "session_changed", session: latest }
    );
    expect(requestMethods(server)).toEqual(["subscribe"]);
    server.pushRaw(encodeFrame(FrameType.Snapshot, channel, bytes));
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: attached,
    });
    expect(requestMethods(server)).toEqual(
      update === "done" ? ["subscribe", "ack"] : ["subscribe"]
    );
  }
);

test("ack on focus after a switch is independent of the previous session's reply", async () => {
  const worker = await start();
  worker.mount(1, "s", { ackOnFocus: true });
  const server = await socket(0);
  const s = session("s", { attention: { state: "done", record: "" } });
  const t = { ...s, id: "t" };
  await server.serve([s, t]);
  bootstrap(server, await server.opened("s"), s);
  worker.to(1, { type: "focus", focused: true });
  const first = await server.request("ack");
  worker.to(1, { type: "attach", session: "t" });
  bootstrap(server, await server.opened("t"), t);
  const second = await server.request("ack", first.id);
  expect(second.params).toEqual({ session: "t" });
  await settleAck(server, first.id, []);
  server.push(FrameType.Event, 0, { ...doneReport(1), id: "t" });
  expect(ackRequests(server)).toHaveLength(2);
  await settleAck(server, second.id, []);
  expect(ackRequests(server)).toHaveLength(3);
});

test("a read-only terminal repaints locally without reporting its viewport or sending input", async () => {
  const worker = await start();
  worker.mount(1, "s", { readOnly: true });
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  expect(server.bodies(FrameType.Open).at(-1)!.body).toEqual({
    session: "s",
    read_only: true,
  });
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toBeDefined();
  });
  const before = worker.posted.length;
  for (const cols of [96, 102, 120]) {
    worker.to(1, {
      type: "viewport",
      size: { cols, rows: 24 },
      profile: { bg: "#102030" },
      active: true,
    });
  }
  expect(worker.posted.slice(before).map((m) => m.type)).toContain("frame");
  expect(server.bodies(FrameType.Viewport)).toEqual([]);
  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  worker.to(1, { type: "paste", text: "pasted" });
  await Promise.resolve();
  expect(server.sent.filter((f) => f.header.type === FrameType.Input)).toEqual(
    []
  );
  expect(server.bodies(FrameType.Request).map((r) => r.body.method)).toEqual([
    "subscribe",
  ]);
});

test("detach leaves the terminal attached to none until it attaches again", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  worker.to(1, { type: "detach" });
  expect(
    server.sent.some(
      (f) => f.header.type === FrameType.Close && f.header.channel === channel
    )
  ).toBe(true);
  expect(worker.links().at(-1)).toEqual({
    state: "connected",
    session: undefined,
  });
  worker.to(1, { type: "attach", session: "s" });
  expect(await server.opened("s")).not.toBe(channel);
});

test("the link: connected to a session, its exit, then removed for good", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.links()).toContainEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.push(FrameType.Exited, channel, {
    seq: 1,
    offset: 0,
    exit: { code: 3 },
  });
  server.push(FrameType.Closed, channel, { reason: "removed" });
  await vi.waitFor(() => {
    expect(worker.links()).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      { state: "connected", session: session("s") },
      { state: "ended", reason: "exited", exit: { code: 3 }, retry: false },
      { state: "ended", reason: "removed", retry: false },
    ]);
  });
});

test("the link: detached by another client, for good", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.links()).toContainEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.push(FrameType.Closed, channel, {
    reason: "detached",
    message: "taken over",
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "ended",
      reason: "detached",
      message: "taken over",
      retry: false,
    });
  });
  server.close();
  const next = await socket(1);
  await next.serve([session("s")]);
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
  expect(next.bodies(FrameType.Open)).toEqual([]);
});

test("a desync reopens after the backoff on a fresh channel and attaches again", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const first = await server.opened("s");
  bootstrap(server, first, session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.pushRaw(encodeFrame(FrameType.Output, first, output(3, "x")));
  expect(worker.links().at(-1)).toEqual({
    state: "ended",
    reason: "error",
    message: "OUTPUT at 3, expected 0",
    retry: true,
  });
  expect(
    server.sent.some(
      (f) => f.header.type === FrameType.Close && f.header.channel === first
    )
  ).toBe(true);
  expect(server.bodies(FrameType.Open)).toHaveLength(1);

  await vi.waitFor(() => {
    expect(server.bodies(FrameType.Open)).toHaveLength(2);
  });
  const reopened = server.bodies(FrameType.Open).at(-1)!;
  expect(reopened.channel).not.toBe(first);
  expect(reopened.body).toEqual({
    session: "s",
    viewport: { cols: 80, rows: 24 },
    profile: {},
  });
  bootstrap(server, reopened.channel, session("s"), "again");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  expect(worker.screens().at(-1)).toBe("attached");
});

test("a retryable OPEN error backs off, and a detach during the backoff sends no further OPEN", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  server.push(FrameType.Error, await server.opened("s"), {
    code: "internal",
    message: "try later",
  });
  expect(worker.links().at(-1)).toEqual({
    state: "ended",
    reason: "error",
    code: "internal",
    message: "try later",
    retry: true,
  });
  expect(worker.screens().at(-1)).toBe("internal: try later");

  worker.to(1, { type: "detach" });
  expect(worker.links().at(-1)).toEqual({
    state: "connected",
    session: undefined,
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 600);
  });
  expect(server.bodies(FrameType.Open)).toHaveLength(1);
});

test("an unretryable OPEN error opens nothing more, even after a reconnect", async () => {
  const worker = await start();
  worker.mount(1, "nosuchid");
  const server = await socket(0);
  await server.serve([]);
  server.push(FrameType.Error, await server.opened("nosuchid"), {
    code: "no_such_session",
    message: "no session nosuchid",
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 600);
  });
  expect(server.bodies(FrameType.Open)).toHaveLength(1);

  server.close();
  const next = await socket(1);
  await next.serve([]);
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 600);
  });
  expect(next.bodies(FrameType.Open)).toEqual([]);
});

test("a detach while the connection is down opens nothing when it comes back", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  server.close();
  worker.to(1, { type: "detach" });
  const next = await socket(1);
  await next.serve([session("s")]);
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 20);
  });
  expect(next.bodies(FrameType.Open)).toEqual([]);
});

test("input during subscribe or reopen is rejected and never replayed", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  server.close();
  const next = await socket(1);
  await next.welcome();
  const subscribe = await next.request("subscribe");
  const rejected = () => {
    const before = worker.screens().length;
    worker.to(1, { type: "paste", text: "stale" });
    worker.to(1, { type: "text", text: "k" });
    expect(worker.screens().slice(before)).toEqual([
      "Input not sent: no writable session attached",
      "Input not sent: no writable session attached",
    ]);
  };
  rejected();
  next.push(FrameType.Reply, 0, {
    id: subscribe.id,
    result: { oldest: 1, latest: 0, gap: false },
  });
  const channel = await next.opened("s");
  rejected();
  next.push(FrameType.Attached, channel, {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: session("s"),
  });
  await vi.waitFor(() => {
    expect(worker.screens().at(-1)).toBe("resumed");
  });
  worker.to(1, { type: "paste", text: "fresh" });
  worker.to(1, { type: "text", text: "a" });
  const paste = await next.request("send");
  expect(paste.params).toEqual({
    session: "s",
    data: btoa("fresh"),
    paste: true,
  });
  expect(channelInputs(next)).toEqual([]);
  next.push(FrameType.Reply, 0, { id: paste.id, result: { at: 0 } });
  await vi.waitFor(() => {
    expect(channelInputs(next)).toEqual([[channel, "a"]]);
  });
});

test("switching sessions during a paste discards the remaining chunks and queued keys", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s"), session("t")]);
  bootstrap(server, await server.opened("s"), session("s"), "\x1B[?2004h");
  await vi.waitFor(() => {
    expect(worker.screens().at(-1)).toBe("attached");
  });
  const text = `a${"🌍".repeat(30_000)}`;
  worker.to(1, { type: "paste", text });
  worker.to(1, { type: "text", text: "stale" });
  const first = await server.request("send");
  expect(server.bodies(FrameType.Request)).toHaveLength(2);
  server.push(FrameType.Reply, 0, { id: first.id, result: { at: 0 } });
  const second = await server.request("send", first.id);
  const sent = [first, second]
    .map(({ params }) => {
      expect(params.paste).toBe(true);
      return new TextDecoder("utf-8", { fatal: true }).decode(
        Buffer.from(String(params.data), "base64")
      );
    })
    .join("");
  expect(sent.length).toBeLessThan(text.length);
  expect(sent).toBe(text.slice(0, sent.length));
  worker.to(1, { type: "attach", session: "t" });
  server.push(FrameType.Reply, 0, { id: second.id, result: { at: 0 } });
  const channel = await server.opened("t");
  bootstrap(server, channel, session("t"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("t"),
    });
  });
  worker.to(1, { type: "text", text: "b" });
  await vi.waitFor(() => {
    expect(channelInputs(server)).toEqual([[channel, "b"]]);
  });
  expect(server.bodies(FrameType.Request).map((r) => r.body.method)).toEqual([
    "subscribe",
    "send",
    "send",
  ]);
});

test("a key while the connection is down clears the selection and goes back to the live screen, and sends nothing", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(
    server,
    await server.opened("s"),
    session("s"),
    "l1\r\nl2\r\nl3\r\nl4\r\nl5\r\nl6"
  );
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toEqual({ total: 6, offset: 3, len: 3 });
  });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0 },
    time: 0,
  });
  worker.to(1, { type: "select", action: "drag", at: { x: 2, y: 0 }, time: 1 });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 2, y: 0 },
    time: 2,
    copy: 1,
  });
  worker.to(1, { type: "wheel", rows: -1 });
  expect(worker.selections().map((s) => s.text)).toEqual(["l4"]);
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 2, len: 3 });

  server.close();
  worker.to(1, { type: "text", text: "k" });
  expect(worker.selections().map((s) => s.text)).toEqual(["l4", undefined]);
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 3, len: 3 });
  const next = await socket(1);
  await next.serve([session("s")]);
  await next.opened("s");
  await new Promise((resolve) => {
    setTimeout(resolve, 20);
  });
  expect(
    [...server.sent, ...next.sent].filter(
      (f) => f.header.type === FrameType.Input
    )
  ).toEqual([]);
});

test("partial and empty profiles reset omitted colours to the session defaults", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  const size = { cols: 80, rows: 24 };
  for (const { profile, frame } of browser.profiles) {
    const before = worker.of("frame").length;
    worker.to(1, { type: "viewport", size, profile, active: true });
    expect(worker.of("frame").slice(before)).toMatchObject([{ frame }]);
  }
  expect(server.bodies(FrameType.Viewport)).toEqual(
    browser.profiles.map(({ profile }) => ({
      channel,
      body: { ...size, profile },
    }))
  );
});

test("a colour change while the connection is down repaints the screen at once and reaches the session in the reopen", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  server.close();
  const before = worker.posted.length;
  const profile = { bg: "#102030" };
  worker.to(1, {
    type: "viewport",
    size: { cols: 80, rows: 24 },
    profile,
    active: true,
  });
  expect(worker.posted.slice(before).map((m) => m.type)).toEqual(["frame"]);
  const next = await socket(1);
  await next.serve([session("s")]);
  const channel = await next.opened("s");
  expect(
    next.bodies(FrameType.Open).find((o) => o.channel === channel)?.body.profile
  ).toEqual(profile);
  expect([
    ...server.bodies(FrameType.Viewport),
    ...next.bodies(FrameType.Viewport),
  ]).toEqual([]);
});

test("a reopen takes the size back in its OPEN, so the page's next input after the resume sends no VIEWPORT", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const first = await server.opened("s");
  bootstrap(server, first, session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.push(FrameType.Resized, first, {
    seq: 1,
    offset: 0,
    cols: 20,
    rows: 5,
  });

  server.close();
  const next = await socket(1);
  await next.serve([session("s")]);
  const channel = await next.opened("s");
  const open = next
    .bodies(FrameType.Open)
    .find((o) => o.channel === channel)!.body;
  expect(open.viewport).toEqual({ cols: 80, rows: 24 });
  const resume = open.resume as Record<string, number>;
  next.push(FrameType.Attached, channel, {
    ...resume,
    cols: 20,
    rows: 5,
    session: session("s"),
  });
  await vi.waitFor(() => {
    expect(worker.screens().at(-1)).toBe("resumed");
  });
  worker.to(1, { type: "key", input: key("KeyB", { key: "b" }) });
  await vi.waitFor(() => {
    expect(
      next.sent.filter(
        (f) => f.header.type === FrameType.Input && f.header.channel === channel
      )
    ).toHaveLength(1);
  });
  expect(
    next.bodies(FrameType.Viewport).filter((v) => v.channel === channel)
  ).toEqual([]);
});

test.each([
  [
    "CLOSED removed",
    (server: FakeSocket, channel: number) => {
      server.push(FrameType.Closed, channel, { reason: "removed" });
    },
    "closed: removed",
  ],
  [
    "a desync",
    (server: FakeSocket, channel: number) => {
      server.pushRaw(encodeFrame(FrameType.Output, channel, output(3, "x")));
    },
    "ClientError: OUTPUT at 3, expected 0",
  ],
  [
    "an ending ERROR",
    (server: FakeSocket, channel: number) => {
      server.push(FrameType.Error, channel, {
        code: "internal",
        message: "later",
      });
    },
    "internal: later",
  ],
])(
  "%s while text is selected posts its status, clears the selection, then posts the ended link",
  async (_, end, status) => {
    const worker = await start();
    worker.mount(1, "s");
    const server = await socket(0);
    await server.serve([session("s")]);
    const channel = await server.opened("s");
    bootstrap(server, channel, session("s"), "one two");
    await vi.waitFor(() => {
      expect(worker.scrollbar()).toBeDefined();
    });
    worker.to(1, {
      type: "select",
      action: "press",
      at: { x: 0, y: 0 },
      time: 0,
    });
    worker.to(1, {
      type: "select",
      action: "drag",
      at: { x: 3, y: 0 },
      time: 1,
    });
    worker.to(1, {
      type: "select",
      action: "release",
      at: { x: 3, y: 0 },
      time: 2,
      copy: 1,
    });
    expect(worker.selections().at(-1)?.text).toBe("one");

    const before = worker.posted.length;
    end(server, channel);
    const link = worker.links().at(-1);
    expect(link?.state).toBe("ended");
    expect(
      worker.posted
        .slice(before)
        .filter(
          (m) =>
            m.type === "status" || m.type === "link" || m.type === "selection"
        )
    ).toEqual<ToPage[]>([
      { type: "status", mount: 1, text: status },
      { type: "selection", mount: 1, text: undefined },
      { type: "link", mount: 1, link: link! },
    ]);
  }
);

test("only a page in use reports its size: OPEN and VIEWPORT carry none until it is active", async () => {
  const worker = await start();
  worker.mount(1, "s", { active: false });
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  expect(server.bodies(FrameType.Open).at(-1)!.body).toEqual({ session: "s" });
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.links()).toContainEqual({
      state: "connected",
      session: session("s"),
    });
  });

  const size = { cols: 100, rows: 30 };
  worker.to(1, {
    type: "viewport",
    size,
    profile: { scheme: "dark" },
    active: false,
  });
  expect(server.bodies(FrameType.Viewport)).toEqual([]);
  worker.to(1, {
    type: "viewport",
    size,
    profile: { scheme: "dark" },
    active: true,
  });
  expect(server.bodies(FrameType.Viewport)).toEqual([
    { channel, body: { ...size, profile: { scheme: "dark" } } },
  ]);
});

test("a program's title and working directory reach the page as they change", async () => {
  const worker = await start();
  const server = await socket(0);
  await server.serve([session("s")]);
  const changed = { ...session("s"), title: "vim notes.md", pwd: "/tmp/work" };
  const event = { seq: 1, event: "session_changed", session: changed };
  server.push(FrameType.Event, 0, event);
  await vi.waitFor(() => {
    expect(worker.posted.slice(-2)).toEqual([
      { type: "sessions", sessions: [changed] },
      { type: "event", event },
    ]);
  });
});

test("every event reaches the page, whichever session it is of", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s"), session("t")]);
  const bells = [
    { seq: 2, event: "bell", id: "t" },
    { seq: 3, event: "bell", id: "s" },
  ];
  for (const bell of bells) {
    server.push(FrameType.Event, 0, bell);
  }
  await vi.waitFor(() => {
    expect(worker.events()).toEqual(bells);
  });
});

test("the link: an exited or refused session ends it, a server stopping is retried", async () => {
  const worker = await start();
  worker.mount(1, "old");
  const server = await socket(0);
  await server.serve([session("old", { status: "exited" })]);
  const exited = {
    ...session("old", { status: "exited" }),
    exit: { signal: "HUP" },
  };
  bootstrap(server, await server.opened("old"), exited);
  await vi.waitFor(() => {
    expect(worker.links().slice(1)).toEqual<Link[]>([
      { state: "connected", session: exited },
      {
        state: "ended",
        reason: "exited",
        exit: { signal: "HUP" },
        retry: false,
      },
    ]);
  });

  worker.to(1, { type: "attach", session: "gone" });
  server.push(FrameType.Error, await server.opened("gone"), {
    code: "no_such_session",
    message: "no session gone",
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "ended",
      reason: "no_such_session",
      code: "no_such_session",
      message: "no session gone",
      retry: false,
    });
  });

  worker.to(1, { type: "attach", session: "s" });
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  server.push(FrameType.Closed, channel, { reason: "stopping" });
  server.close();
  await vi.waitFor(() => {
    expect(worker.links().slice(-3)).toEqual<Link[]>([
      { state: "ended", reason: "stopping", retry: true },
      { state: "ended", reason: "closed", retry: true },
      { state: "connecting", attempt: 1 },
    ]);
  });
  const next = await socket(1);
  await next.serve([session("s", { status: "restored" })], {
    incarnation: "j",
    gap: true,
  });
  bootstrap(next, await next.opened("s"), session("s", { status: "restored" }));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s", { status: "restored" }),
    });
  });
});

test("the link: an answered connection's error ends it, and nothing reconnects until a terminal attaches", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.push(FrameType.Error, 0, {
    code: "protocol_error",
    message: "bad frame",
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "ended",
      reason: "error",
      code: "protocol_error",
      message: "bad frame",
      retry: false,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(1);
  expect(worker.links().at(-1)?.state).toBe("ended");
  worker.to(1, { type: "attach", session: "s" });
  const next = await socket(1);
  await next.serve([session("s")]);
  bootstrap(next, await next.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().slice(-2)).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      { state: "connected", session: session("s") },
    ]);
  });
});

test("the link ends if the initial subscription cannot fit", async () => {
  const worker = await start();
  worker.mount(1);
  const server = await socket(0);
  await vi.waitFor(() => {
    expect(server.bodies(FrameType.Hello)).toHaveLength(1);
  });
  const greeting = welcome("i", ENGINE);
  server.push(FrameType.Welcome, 0, {
    ...greeting,
    limits: { ...greeting.limits, control_body: 16 },
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toMatchObject({
      state: "ended",
      reason: "error",
      retry: false,
    });
  });
  expect(server.bodies(FrameType.Request)).toEqual([]);
});

test("the link: a refused subscription closes the connection for good", async () => {
  const worker = await start();
  worker.mount(1);
  const server = await socket(0);
  await server.welcome();
  const subscribe = await server.request("subscribe");
  server.push(FrameType.Error, 0, {
    id: subscribe.id,
    code: "internal",
    message: "no",
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "ended",
      reason: "error",
      code: "internal",
      message: "no",
      retry: false,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(1);
  expect(worker.links().at(-1)?.state).toBe("ended");
});

test("the link: a connection lost while subscribing is retried, not refused", async () => {
  const worker = await start();
  worker.mount(1);
  const server = await socket(0);
  await server.welcome();
  await server.request("subscribe");
  server.close();
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({ state: "connecting", attempt: 1 });
  });
  expect(worker.links()).not.toContainEqual(
    expect.objectContaining({ retry: false })
  );
  await (await socket(1)).serve();
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
});

test("a gap snapshot that includes the exit stays ended on reconnect", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  const exited = session("s", {
    status: "exited",
    offset: 100,
    marker: 1,
    exit: { code: 37 },
  });
  server.push(FrameType.Gap, channel, { from: 0, to: exited.offset });
  bootstrap(server, channel, exited, "final");
  const ended = {
    state: "ended",
    reason: "exited",
    exit: exited.exit,
    retry: false,
  };
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual(ended);
  });
  server.close();
  const next = await socket(1);
  await next.serve([exited]);
  const reopened = await next.opened("s");
  expect(next.bodies(FrameType.Open)[0]!.body.resume).toBeUndefined();
  bootstrap(next, reopened, exited, "final");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual(ended);
  });
});

test("the link: a resume onto a session that exited meanwhile ends once, at its EXITED", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  server.close();
  const next = await socket(1);
  const exited = { ...session("s", { status: "exited" }), exit: { code: 0 } };
  await next.serve([exited]);
  const channel = await next.opened("s");
  expect(next.bodies(FrameType.Open).at(-1)?.body.resume).toEqual({
    incarnation: "i",
    offset: 0,
    marker: 0,
  });
  next.push(FrameType.Attached, channel, {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: exited,
  });
  next.push(FrameType.Exited, channel, {
    seq: 1,
    offset: 0,
    exit: { code: 0 },
  });
  await vi.waitFor(() => {
    expect(worker.links().slice(-2)).toEqual<Link[]>([
      { state: "connected", session: exited },
      { state: "ended", reason: "exited", exit: { code: 0 }, retry: false },
    ]);
  });
  expect(
    worker.links().filter((l) => l.state === "ended" && l.reason === "exited")
  ).toHaveLength(1);
});

test("the link: a server refusing the handshake ends it; a lost one is tried again", async () => {
  const refused = await start();
  refused.mount(1);
  const server = await socket(0);
  await vi.waitFor(() => {
    expect(server.bodies(FrameType.Hello)).toHaveLength(1);
  });
  server.push(FrameType.Error, 0, {
    code: "version_mismatch",
    message: "version 2 only",
  });
  await vi.waitFor(() => {
    expect(refused.links()).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      {
        state: "ended",
        reason: "error",
        code: "version_mismatch",
        message: "version 2 only",
        retry: false,
      },
    ]);
  });

  const lost = await start();
  lost.mount(1);
  const first = await socket(1);
  await vi.waitFor(() => {
    expect(first.bodies(FrameType.Hello)).toHaveLength(1);
  });
  first.close();
  await vi.waitFor(() => {
    expect(lost.links()).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      { state: "connecting", attempt: 2 },
    ]);
  });
  await (await socket(2)).serve();
  await vi.waitFor(() => {
    expect(lost.links().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
});

test("the HELLO names the client the page gave", async () => {
  run().send({
    type: "init",
    wasm: "w",
    url: "wss://127.0.0.1:7438/",
    client: { name: "clankerspace", version: "9" },
  });
  const server = await socket(0);
  await vi.waitFor(() => {
    expect(server.bodies(FrameType.Hello).at(0)?.body.client).toEqual({
      name: "clankerspace",
      version: "9",
    });
  });
});

test("an engine that does not load fails the client", async () => {
  vi.stubGlobal("fetch", async () => ({
    ok: true,
    arrayBuffer: async () => new ArrayBuffer(8),
  }));
  const { posted, send } = run();
  send({
    type: "init",
    wasm: "w",
    url: "wss://127.0.0.1:7438/",
    client: undefined,
  });
  await vi.waitFor(() => {
    expect(posted.at(0)?.type).toBe("failed");
  });
  expect(FakeSocket.all).toEqual([]);
});

test("the wheel and Shift+PageUp scroll the history; input goes back to the live screen", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"), "l1\r\nl2\r\nl3\r\nl4\r\nl5\r\nl6");
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toEqual({ total: 6, offset: 3, len: 3 });
  });
  const inputs = () =>
    server.sent
      .filter((f) => f.header.type === FrameType.Input)
      .map((f) => new TextDecoder().decode(f.payload));

  worker.to(1, { type: "wheel", rows: -1 });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 2, len: 3 });
  worker.to(1, { type: "key", input: key("PageUp", { shift: true }) });
  worker.to(1, {
    type: "key",
    input: key("PageUp", { shift: true, action: "release" }),
  });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 0, len: 3 });
  worker.to(1, { type: "key", input: key("End", { shift: true }) });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 3, len: 3 });
  worker.to(1, { type: "key", input: key("Home", { shift: true }) });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 0, len: 3 });
  worker.to(1, {
    type: "key",
    input: key("ShiftLeft", { key: "Shift", shift: true }),
  });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 0, len: 3 });

  worker.to(1, { type: "view", rows: 2 });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 2, len: 3 });
  worker.to(1, { type: "view", rows: "live" });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 3, len: 3 });
  worker.to(1, { type: "view", rows: -3 });
  expect(worker.scrollbar()).toEqual({ total: 6, offset: 0, len: 3 });

  server.pushRaw(encodeFrame(FrameType.Output, channel, output(0, "\r\nl7")));
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toEqual({ total: 7, offset: 0, len: 3 });
  });
  expect(inputs()).toEqual([]);

  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  expect(worker.scrollbar()).toEqual({ total: 7, offset: 4, len: 3 });
  worker.to(1, { type: "wheel", rows: -1 });
  worker.to(1, { type: "text", text: "日本" });
  expect(worker.scrollbar()).toEqual({ total: 7, offset: 4, len: 3 });
  await vi.waitFor(() => {
    expect(inputs()).toEqual(["a", "日本"]);
  });
});

test("on the alternate screen the wheel is arrow keys and Shift+PageUp is a key", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"), "l1\r\nl2\r\nl3\r\nl4\x1B[?1049h");
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toEqual({ total: 3, offset: 0, len: 3 });
  });
  const inputs = () =>
    server.sent
      .filter((f) => f.header.type === FrameType.Input)
      .map((f) => new TextDecoder().decode(f.payload));

  worker.to(1, { type: "wheel", rows: -2 });
  worker.to(1, { type: "wheel", rows: 1 });
  worker.to(1, { type: "key", input: key("PageUp", { shift: true }) });
  await vi.waitFor(() => {
    expect(inputs()).toEqual(["\x1B[A\x1B[A", "\x1B[B", "\x1B[5;2~"]);
  });
  expect(worker.scrollbar()).toEqual({ total: 3, offset: 0, len: 3 });

  server.pushRaw(
    encodeFrame(FrameType.Output, channel, output(0, "\x1B[?1007l"))
  );
  worker.to(1, { type: "wheel", rows: -2 });
  await new Promise((resolve) => {
    setTimeout(resolve, 50);
  });
  expect(inputs()).toHaveLength(3);
});

test("unmounting after a click releases the gesture and all its WASM event handles", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  const calls = vi.spyOn(Engine.prototype, "call");
  try {
    const at = { x: 1, y: 0 };
    worker.to(1, { type: "select", action: "press", at, time: 0 });
    worker.to(1, { type: "select", action: "release", at, time: 1, copy: 1 });
    worker.send({ type: "unmount", mount: 1 });
    const count = (name: string) =>
      calls.mock.calls.filter(([call]) => call === name).length;
    for (const handle of [
      "ghostty_selection_gesture",
      "ghostty_selection_gesture_event",
    ]) {
      expect(count(`${handle}_new`)).toBeGreaterThan(0);
      expect(count(`${handle}_free`)).toBe(count(`${handle}_new`));
    }
  } finally {
    calls.mockRestore();
  }
});

test("a drag selects and copies on release; a click, input or a new screen clears it", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"), "one two\r\nthree four five");
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toBeDefined();
  });
  const selections = () =>
    worker
      .selections()
      .filter((m) => m.text !== undefined || m.copy === undefined);
  const answer = () => worker.selections().at(-1);
  const selectedRows = () =>
    worker.posted
      .flatMap((m) =>
        m.type === "frame" ? [m.frame.lines.map((l) => l.selection)] : []
      )
      .at(-1);

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 4.2, y: 0.5 },
    time: 1000,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 2.6, y: 1.5 },
    time: 0,
  });
  expect(selectedRows()).toEqual([[4, 9], [0, 2], undefined]);
  expect(selections()).toEqual([]);
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 2.6, y: 1.5 },
    time: 1100,
    copy: 1,
  });
  expect(selections()).toEqual([
    { type: "selection", mount: 1, text: "two\nthr", copy: 1 },
  ]);

  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  expect(selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
  });
  expect(selectedRows()).toEqual([undefined, undefined, undefined]);

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 1, y: 1.5 },
    time: 5000,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 1, y: 1.5 },
    time: 5050,
    copy: 2,
  });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 1, y: 1.5 },
    time: 5100,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 1, y: 1.5 },
    time: 5150,
    copy: 3,
  });
  expect(selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: "three",
    copy: 3,
  });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 1, y: 0.5 },
    time: 9000,
  });
  expect(selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 1, y: 0.5 },
    time: 9050,
    copy: 4,
  });
  expect(selections()).toHaveLength(4);
  expect(answer()).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
    copy: 4,
  });

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0.5 },
    time: 20_000,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 5, y: 0.5 },
    time: 0,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 5, y: 0.5 },
    time: 20_100,
    copy: 5,
  });
  expect(selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: "one t",
    copy: 5,
  });
  server.push(FrameType.Gap, channel, { from: 0, to: 10 });
  expect(selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
  });

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0.5 },
    time: 30_000,
  });
  bootstrap(server, channel, session("s"), "new screen");
  await vi.waitFor(() => {
    expect(worker.links().filter((l) => l.state === "connected")).toHaveLength(
      2
    );
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 5, y: 0.5 },
    time: 0,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 5, y: 0.5 },
    time: 30_100,
    copy: 6,
  });
  expect(answer()).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
    copy: 6,
  });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0.5 },
    time: 40_000,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 5, y: 0.5 },
    time: 0,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 5, y: 0.5 },
    time: 40_100,
    copy: 7,
  });
  expect(answer()).toEqual({
    type: "selection",
    mount: 1,
    text: "new s",
    copy: 7,
  });

  worker.to(1, { type: "detach" });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0.5 },
    time: 50_000,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 5, y: 0.5 },
    time: 50_100,
    copy: 8,
  });
  expect(answer()).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
    copy: 8,
  });
});

test("a page still in use takes the size back at its next input after another client resized the session", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  await vi.waitFor(() => {
    expect(worker.scrollbar()).toBeDefined();
  });
  const size = { cols: 10, rows: 3 };
  worker.to(1, { type: "viewport", size, profile: {}, active: true });
  expect(server.bodies(FrameType.Viewport)).toHaveLength(1);
  server.push(FrameType.Resized, channel, {
    seq: 1,
    offset: 0,
    cols: 10,
    rows: 3,
  });
  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  await vi.waitFor(() => {
    expect(
      server.sent.filter((f) => f.header.type === FrameType.Input)
    ).toHaveLength(1);
  });
  expect(server.bodies(FrameType.Viewport)).toHaveLength(1);
  server.push(FrameType.Resized, channel, {
    seq: 2,
    offset: 0,
    cols: 20,
    rows: 5,
  });
  worker.to(1, { type: "wheel", rows: -1 });
  worker.to(1, { type: "key", input: key("KeyB", { key: "b" }) });
  expect(server.bodies(FrameType.Viewport)).toEqual([
    { channel, body: { ...size, profile: {} } },
    { channel, body: { ...size, profile: {} } },
  ]);
});

test("one frame per mount waits for paint while burst rows accumulate in the engine", async () => {
  const worker = await start(false);
  const server = await socket(0);
  await server.serve([session("s"), session("t")]);
  worker.mount(1, "s", { active: false });
  worker.mount(2, "t");
  const channel = await server.opened("s");
  const other = await server.opened("t");
  const extracts = vi.spyOn(RenderState.prototype, "updatePacked");
  const frames = (mount = 1) =>
    worker.posted.flatMap((m) =>
      m.type === "frame" && m.mount === mount ? [m.frame] : []
    );
  const term = engine.terminalNew(10, 3);
  term.write(new TextEncoder().encode("hello"));
  try {
    bootstrap(server, channel, session("s"));
    bootstrap(server, other, session("t"));
    expect(extracts).toHaveBeenCalledTimes(2);
    let offset = 0;
    for (let i = 0; i < 40; i++) {
      const text = `\x1B[${(i % 3) + 1};1Hrow-${i}`;
      term.write(new TextEncoder().encode(text));
      server.pushRaw(
        encodeFrame(FrameType.Output, channel, output(offset, text))
      );
      offset += new TextEncoder().encode(text).length;
      worker.to(1, {
        type: "viewport",
        size: { cols: 10, rows: 3 },
        profile: {},
        active: false,
      });
    }
    expect(frames()).toHaveLength(1);
    expect(extracts).toHaveBeenCalledTimes(2);
    worker.to(2, { type: "painted" });
    server.pushRaw(encodeFrame(FrameType.Output, other, output(0, "x")));
    expect(frames(2)).toHaveLength(2);
    expect(frames()).toHaveLength(1);
    worker.to(1, { type: "painted" });
    expect(frames()).toHaveLength(2);
    expect(frames()[1]!.full).toBe(false);
    const screen: PackedFrame["lines"] = [];
    for (const frame of frames()) {
      for (const row of frame.lines) {
        screen[row.y] = row;
      }
    }
    const expected = new RenderState(engine);
    const final = expected.updatePacked(term);
    expect(screen).toEqual(final.lines);
    expect(frames().at(-1)!.cursor).toEqual(final.cursor);
    expected.free();
    server.push(FrameType.Resized, channel, {
      seq: 1,
      offset,
      cols: 12,
      rows: 4,
    });
    term.resize(12, 4);
    expect(frames()).toHaveLength(2);
    worker.to(1, { type: "painted" });
    expect(frames()).toHaveLength(3);
    const resized = new RenderState(engine);
    expect(frames().at(-1)).toEqual(resized.updatePacked(term));
    resized.free();
    worker.to(1, { type: "painted" });
    expect(frames()).toHaveLength(3);
  } finally {
    extracts.mockRestore();
    term.free();
    worker.send({ type: "unmount", mount: 1 });
    worker.send({ type: "unmount", mount: 2 });
  }
});

test("output clears an invalidated selection while a frame is still waiting for paint", async () => {
  const worker = await start(false);
  const server = await socket(0);
  await server.serve([session("s")]);
  worker.mount(1, "s");
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"));
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0.2, y: 0.5 },
    time: 1000,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 2.6, y: 0.5 },
    time: 0,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 2.6, y: 0.5 },
    time: 1100,
    copy: 1,
  });
  expect(worker.selections().at(-1)?.text).toBe("hel");
  server.pushRaw(
    encodeFrame(FrameType.Output, channel, output(0, "\x1B[?1049h"))
  );
  expect(worker.selections().at(-1)).toEqual({
    type: "selection",
    mount: 1,
    text: undefined,
  });
  expect(worker.posted.filter((m) => m.type === "frame")).toHaveLength(1);
  worker.send({ type: "unmount", mount: 1 });
});

test("hidden mounts skip extraction and return with a full frame even without focus", async () => {
  const worker = await start(false);
  const server = await socket(0);
  await server.serve([session("s")]);
  worker.mount(1, "s", { active: false, visible: false });
  const channel = await server.opened("s");
  const frames = () =>
    worker.posted.flatMap((m) => (m.type === "frame" ? [m.frame] : []));
  const extracts = vi.spyOn(RenderState.prototype, "updatePacked");
  try {
    bootstrap(server, channel, session("s"));
    worker.to(1, { type: "repaint" });
    expect(extracts).not.toHaveBeenCalled();
    worker.to(1, { type: "visibility", visible: true });
    expect(frames()).toHaveLength(1);
    expect(frames()[0]!.full).toBe(true);
    worker.to(1, { type: "visibility", visible: false });
    worker.to(1, { type: "painted" });
    server.pushRaw(
      encodeFrame(FrameType.Output, channel, output(0, "\r\nnew"))
    );
    worker.to(1, { type: "repaint" });
    expect(extracts).toHaveBeenCalledTimes(1);
    expect(frames()).toHaveLength(1);
    worker.to(1, { type: "visibility", visible: true });
    expect(frames()).toHaveLength(2);
    expect(frames()[1]!.full).toBe(true);
    const { cells } = frames()[1]!.lines[1]!;
    expect(
      Array.from({ length: cells.data.length / PACKED_STRIDE }, (_, x) =>
        packedText(cells, x)
      ).join("")
    ).toBe("new");
    worker.to(1, { type: "painted" });
    worker.to(1, {
      type: "viewport",
      size: { cols: 10, rows: 3 },
      profile: {},
      active: false,
    });
    expect(frames()).toHaveLength(3);
    expect(server.bodies(FrameType.Viewport)).toHaveLength(0);
  } finally {
    extracts.mockRestore();
    worker.send({ type: "unmount", mount: 1 });
  }
});

test("a retryable WebSocket close surfaces its code and reason on the link and reconnects", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  server.close(1001, "going away");
  await vi.waitFor(() => {
    expect(worker.connectionLinks().slice(-2)).toEqual<Link[]>([
      {
        state: "ended",
        reason: "closed",
        close: { code: 1001, reason: "going away" },
        retry: true,
      },
      { state: "connecting", attempt: 1 },
    ]);
  });
  expect(worker.links().slice(-2)).toEqual<Link[]>([
    {
      state: "ended",
      reason: "closed",
      close: { code: 1001, reason: "going away" },
      retry: true,
    },
    { state: "connecting", attempt: 1 },
  ]);

  const next = await socket(1);
  await next.serve([session("s")]);
  const channel = await next.opened("s");
  next.push(FrameType.Attached, channel, {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: session("s"),
  });
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
});

test("a 4xxx WebSocket close stops retrying, surfaces code and reason, and reconnect resumes mounts", async () => {
  const worker = await start();
  worker.mount(1, "s");
  const server = await socket(0);
  await server.serve([session("s")]);
  bootstrap(server, await server.opened("s"), session("s"));
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  server.close(4001, "signed out");
  const ended: Link = {
    state: "ended",
    reason: "closed",
    close: { code: 4001, reason: "signed out" },
    retry: false,
  };
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toEqual(ended);
  });
  expect(worker.links().at(-1)).toEqual(ended);
  expect(worker.screens().at(-1)).toBe("closed (4001): signed out");

  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(1);

  worker.send({ type: "reconnect" });
  const next = await socket(1);
  await next.serve([session("s")]);
  const channel = await next.opened("s");
  next.push(FrameType.Attached, channel, {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: session("s"),
  });
  await vi.waitFor(() => {
    expect(worker.links().slice(-2)).toEqual<Link[]>([
      { state: "connecting", attempt: 1 },
      { state: "connected", session: session("s") },
    ]);
  });
});

test("a 4xxx WebSocket close before WELCOME or before open stops retrying and surfaces code and reason", async () => {
  const beforeWelcome = await start();
  beforeWelcome.mount(1);
  const first = await socket(0);
  await vi.waitFor(() => {
    expect(first.bodies(FrameType.Hello)).toHaveLength(1);
  });
  first.close(4003, "forbidden");
  const forbidden: Link = {
    state: "ended",
    reason: "closed",
    close: { code: 4003, reason: "forbidden" },
    retry: false,
  };
  await vi.waitFor(() => {
    expect(beforeWelcome.connectionLinks().at(-1)).toEqual(forbidden);
  });
  expect(beforeWelcome.links().at(-1)).toEqual(forbidden);
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(1);

  FakeSocket.onCreate = (s) => {
    queueMicrotask(() => {
      s.close(4004, "archived");
    });
    return false;
  };
  const beforeOpen = await start();
  await socket(1);
  const archived: Link = {
    state: "ended",
    reason: "closed",
    close: { code: 4004, reason: "archived" },
    retry: false,
  };
  await vi.waitFor(() => {
    expect(beforeOpen.connectionLinks().at(-1)).toEqual(archived);
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(2);
});

test("shouldReconnect protocol lets the page retry 4xxx closes and stop retryable ones", async () => {
  const worker = await start(true, { shouldReconnect: true });
  const first = await socket(0);
  await first.serve();
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });

  first.close(4002, "ticket expired");
  await vi.waitFor(() => {
    expect(worker.of("shouldReconnect")).toHaveLength(1);
  });
  expect(worker.of("shouldReconnect")[0]).toMatchObject({
    close: { code: 4002, reason: "ticket expired" },
    attempt: 0,
  });
  worker.send({
    type: "shouldReconnect",
    id: worker.of("shouldReconnect")[0]!.id,
    retry: true,
  });
  await vi.waitFor(() => {
    expect(worker.connectionLinks().slice(-2)).toEqual<Link[]>([
      {
        state: "ended",
        reason: "closed",
        close: { code: 4002, reason: "ticket expired" },
        retry: true,
      },
      { state: "connecting", attempt: 1 },
    ]);
  });

  const second = await socket(1);
  await vi.waitFor(() => {
    expect(second.bodies(FrameType.Hello)).toHaveLength(1);
  });
  second.close(1006, "");
  await vi.waitFor(() => {
    expect(worker.of("shouldReconnect")).toHaveLength(2);
  });
  expect(worker.of("shouldReconnect")[1]).toMatchObject({
    close: { code: 1006, reason: "" },
    attempt: 1,
  });
  worker.send({
    type: "shouldReconnect",
    id: worker.of("shouldReconnect")[1]!.id,
    retry: false,
  });
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toEqual<Link>({
      state: "ended",
      reason: "closed",
      close: { code: 1006, reason: "" },
      retry: false,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(2);
});

test("dynamic url protocol resolves a fresh URL on every attempt and stops on error", async () => {
  const worker = await start(true, { url: undefined });
  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(1);
  });
  worker.send({
    type: "url",
    id: worker.of("url")[0]!.id,
    url: "wss://proxy.test/?ticket=1",
  });
  const first = await socket(0);
  expect(first.url).toBe("wss://proxy.test/?ticket=1");
  await first.serve();

  first.close(1006, "");
  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(2);
  });
  worker.send({
    type: "url",
    id: worker.of("url")[1]!.id,
    url: "wss://proxy.test/?ticket=2",
  });
  const second = await socket(1);
  expect(second.url).toBe("wss://proxy.test/?ticket=2");
  await second.serve();

  worker.send({ type: "reconnect" });
  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(3);
  });
  expect(second.closed).toBe(true);
  worker.send({
    type: "url",
    id: worker.of("url")[2]!.id,
    url: "wss://proxy.test/?ticket=3",
  });
  const third = await socket(2);
  expect(third.url).toBe("wss://proxy.test/?ticket=3");
  await third.serve();

  worker.send({ type: "reconnect" });
  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(4);
  });
  worker.send({
    type: "url",
    id: worker.of("url")[3]!.id,
    error: "ticket rejected",
  });
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toEqual<Link>({
      state: "ended",
      reason: "error",
      message: "ticket rejected",
      retry: false,
    });
  });
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(3);
});

test("explicit reconnect cancels pending backoff and aborts an in-flight connect without duplicate sockets", async () => {
  const worker = await start();
  const first = await socket(0);
  await first.serve();

  first.close(1006, "");
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toMatchObject({
      state: "ended",
      retry: true,
    });
  });
  worker.send({ type: "reconnect" });
  const second = await socket(1);
  await second.serve();
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(2);

  let created = 0;
  FakeSocket.onCreate = () => ++created > 1;
  worker.send({ type: "reconnect" });
  const stalled = await socket(2);
  worker.send({ type: "reconnect" });
  expect(stalled.closed).toBe(true);
  const recovered = await socket(3);
  await recovered.serve();
  await vi.waitFor(() => {
    expect(worker.connectionLinks().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
});

test("dynamic wasm keeps a single socket when WELCOME.engine matches the default HELLO.engine", async () => {
  const fetched: string[] = [];
  vi.stubGlobal("fetch", async (url: string) => {
    fetched.push(url);
    return { ok: true, status: 200, arrayBuffer: async () => wasm };
  });

  const worker = await start(true, { wasm: undefined });
  expect(fetched).toEqual([]);
  worker.mount(1, "s");

  const server = await socket(0);
  await server.welcome("i", ENGINE);
  expect(server.bodies(FrameType.Hello)[0]!.body.engine).toBe(ENGINE);

  await vi.waitFor(() => {
    expect(worker.of("wasm")).toHaveLength(1);
  });
  expect(worker.of("wasm")[0]!.engine).toBe(ENGINE);
  worker.send({
    type: "wasm",
    id: worker.of("wasm")[0]!.id,
    wasm: "http://cdn.test/current.wasm",
  });

  const subscribe = await server.request("subscribe");
  server.push(FrameType.Reply, 0, {
    id: subscribe.id,
    result: { sessions: [session("s")], oldest: 1, latest: 0 },
  });
  const channel = await server.opened("s");
  bootstrap(server, channel, session("s"), "one-step");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  expect(FakeSocket.all).toHaveLength(1);
  expect(fetched).toEqual(["http://cdn.test/current.wasm"]);
});

test("dynamic wasm re-handshakes with a fresh dynamic URL when WELCOME.engine differs, and caches across reconnects", async () => {
  const fetched: string[] = [];
  vi.stubGlobal("fetch", async (url: string) => {
    fetched.push(url);
    return {
      ok: true,
      status: 200,
      arrayBuffer: async () => (url.endsWith("alt.wasm") ? altWasm : wasm),
    };
  });

  const worker = await start(true, { url: undefined, wasm: undefined });
  worker.mount(1, "s");

  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(1);
  });
  worker.send({
    type: "url",
    id: worker.of("url")[0]!.id,
    url: "wss://proxy.test/?ticket=1",
  });
  const probe = await socket(0);
  await probe.welcome("alt-1", ALT_ENGINE);
  expect(probe.bodies(FrameType.Hello)[0]!.body.engine).toBe(ENGINE);

  await vi.waitFor(() => {
    expect(worker.of("wasm")).toHaveLength(1);
  });
  expect(worker.of("wasm")[0]!.engine).toBe(ALT_ENGINE);
  worker.send({
    type: "wasm",
    id: worker.of("wasm")[0]!.id,
    wasm: "http://cdn.test/alt.wasm",
  });

  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(2);
  });
  expect(probe.closed).toBe(true);
  worker.send({
    type: "url",
    id: worker.of("url")[1]!.id,
    url: "wss://proxy.test/?ticket=2",
  });

  const matched = await socket(1);
  expect(matched.url).toBe("wss://proxy.test/?ticket=2");
  await matched.serve([session("s")], {
    incarnation: "alt-1",
    engine: ALT_ENGINE,
  });
  expect(matched.bodies(FrameType.Hello)[0]!.body.engine).toBe(ALT_ENGINE);
  const channel = await matched.opened("s");
  bootstrap(matched, channel, session("s"), "alt-screen");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  matched.close(1006, "");
  await vi.waitFor(() => {
    expect(worker.of("url")).toHaveLength(3);
  });
  worker.send({
    type: "url",
    id: worker.of("url")[2]!.id,
    url: "wss://proxy.test/?ticket=3",
  });
  const reconnected = await socket(2);
  await reconnected.serve([session("s")], {
    incarnation: "alt-1",
    engine: ALT_ENGINE,
  });
  expect(reconnected.bodies(FrameType.Hello)[0]!.body.engine).toBe(ALT_ENGINE);
  const resumedChannel = await reconnected.opened("s");
  expect(
    reconnected
      .bodies(FrameType.Open)
      .find((o) => o.channel === resumedChannel)!.body.resume
  ).toBeDefined();
  expect(worker.of("wasm")).toHaveLength(1);
  expect(fetched).toEqual(["http://cdn.test/alt.wasm"]);
});

test("switching engines across reconnects discards the old attachment and recreates render, selection, and key state", async () => {
  const fetched: string[] = [];
  vi.stubGlobal("fetch", async (url: string) => {
    fetched.push(url);
    return {
      ok: true,
      status: 200,
      arrayBuffer: async () => (url.endsWith("alt.wasm") ? altWasm : wasm),
    };
  });

  const worker = await start(true, { wasm: undefined });
  worker.mount(1, "s");

  const first = await socket(0);
  await first.welcome("a", ENGINE);
  await vi.waitFor(() => {
    expect(worker.of("wasm")).toHaveLength(1);
  });
  worker.send({
    type: "wasm",
    id: worker.of("wasm")[0]!.id,
    wasm: "http://cdn.test/current.wasm",
  });
  const sub1 = await first.request("subscribe");
  first.push(FrameType.Reply, 0, {
    id: sub1.id,
    result: { sessions: [session("s")], oldest: 1, latest: 0 },
  });
  bootstrap(first, await first.opened("s"), session("s"), "engine-one");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });
  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0 },
    time: 0,
  });
  worker.to(1, { type: "select", action: "drag", at: { x: 6, y: 0 }, time: 1 });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 6, y: 0 },
    time: 2,
    copy: 1,
  });
  expect(worker.selections().at(-1)?.text).toBe("engine");

  worker.send({ type: "reconnect" });
  const probe = await socket(1);
  await probe.welcome("b", ALT_ENGINE);
  await vi.waitFor(() => {
    expect(worker.of("wasm")).toHaveLength(2);
  });
  worker.send({
    type: "wasm",
    id: worker.of("wasm")[1]!.id,
    wasm: "http://cdn.test/alt.wasm",
  });

  const second = await socket(2);
  await second.serve([session("s")], {
    incarnation: "b",
    latest: 0,
    gap: true,
    engine: ALT_ENGINE,
  });
  expect(second.bodies(FrameType.Hello)[0]!.body.engine).toBe(ALT_ENGINE);
  const secondChannel = await second.opened("s");
  expect(
    second.bodies(FrameType.Open).find((o) => o.channel === secondChannel)!.body
      .resume
  ).toBeUndefined();
  bootstrap(second, secondChannel, session("s"), "engine-two");
  await vi.waitFor(() => {
    expect(worker.links().at(-1)).toEqual({
      state: "connected",
      session: session("s"),
    });
  });

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0, y: 0 },
    time: 10,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 10, y: 0 },
    time: 11,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 10, y: 0 },
    time: 12,
    copy: 2,
  });
  expect(worker.selections().at(-1)?.text).toBe("engine-two");

  worker.to(1, { type: "key", input: key("KeyA", { key: "a" }) });
  await vi.waitFor(() => {
    expect(
      second.sent.filter(
        (f) =>
          f.header.type === FrameType.Input &&
          f.header.channel === secondChannel
      )
    ).toHaveLength(1);
  });

  worker.send({ type: "reconnect" });
  const backProbe = await socket(3);
  await backProbe.welcome("a", ENGINE);
  const back = await socket(4);
  await back.serve([session("s")], {
    incarnation: "a",
    latest: 0,
    gap: true,
    engine: ENGINE,
  });
  expect(back.bodies(FrameType.Hello)[0]!.body.engine).toBe(ENGINE);
  expect(worker.of("wasm")).toHaveLength(2);
  expect(fetched).toEqual([
    "http://cdn.test/current.wasm",
    "http://cdn.test/alt.wasm",
  ]);
});

test("dynamic wasm reports engine_mismatch or load error without retrying, and retries if the socket drops mid-fetch", async () => {
  const missing = await start(true, { wasm: undefined });
  const s0 = await socket(0);
  await s0.welcome("i", "ghostty-vt@0.0.1");
  await vi.waitFor(() => {
    expect(missing.of("wasm")).toHaveLength(1);
  });
  missing.send({ type: "wasm", id: missing.of("wasm")[0]!.id });
  await vi.waitFor(() => {
    expect(missing.connectionLinks().at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: "no ghostty-vt.wasm provided for engine ghostty-vt@0.0.1",
      retry: false,
    });
  });
  expect(s0.closed).toBe(true);
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(1);

  const wrong = await start(true, { wasm: undefined });
  const s1 = await socket(1);
  await s1.welcome("i", ALT_ENGINE);
  await vi.waitFor(() => {
    expect(wrong.of("wasm")).toHaveLength(1);
  });
  wrong.send({
    type: "wasm",
    id: wrong.of("wasm")[0]!.id,
    wasm: "http://cdn.test/wrong.wasm",
  });
  await vi.waitFor(() => {
    expect(wrong.connectionLinks().at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: `loaded wasm engine ${ENGINE} does not match server engine ${ALT_ENGINE}`,
      retry: false,
    });
  });
  expect(s1.closed).toBe(true);
  await new Promise((resolve) => {
    setTimeout(resolve, 400);
  });
  expect(FakeSocket.all).toHaveLength(2);

  vi.stubGlobal("fetch", async () => ({
    ok: false,
    status: 404,
    arrayBuffer: async () => new ArrayBuffer(0),
  }));
  const broken = await start(true, { wasm: undefined });
  const s2 = await socket(2);
  await s2.welcome("i", ENGINE);
  await vi.waitFor(() => {
    expect(broken.of("wasm")).toHaveLength(1);
  });
  broken.send({
    type: "wasm",
    id: broken.of("wasm")[0]!.id,
    wasm: "http://cdn.test/missing.wasm",
  });
  await vi.waitFor(() => {
    expect(broken.connectionLinks().at(-1)).toMatchObject({
      state: "ended",
      reason: "error",
      retry: false,
    });
  });
  expect(s2.closed).toBe(true);

  vi.stubGlobal("fetch", async () => ({
    ok: true,
    status: 200,
    arrayBuffer: async () => altWasm,
  }));
  const flapping = await start(true, { wasm: undefined });
  const s3 = await socket(3);
  await s3.welcome("i", ALT_ENGINE);
  await vi.waitFor(() => {
    expect(flapping.of("wasm")).toHaveLength(1);
  });
  flapping.send({
    type: "wasm",
    id: flapping.of("wasm")[0]!.id,
    wasm: "http://cdn.test/alt.wasm",
  });
  const s4 = await socket(4);
  await s4.welcome("i", ENGINE);
  await vi.waitFor(() => {
    expect(flapping.connectionLinks().at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: `server engine changed from ${ALT_ENGINE} to ${ENGINE} during handshake`,
      retry: false,
    });
  });
  expect(s4.closed).toBe(true);

  let releaseFetch!: () => void;
  let fetches = 0;
  vi.stubGlobal("fetch", async () => {
    fetches++;
    await new Promise<void>((resolve) => {
      releaseFetch = resolve;
    });
    return { ok: true, status: 200, arrayBuffer: async () => wasm };
  });
  const dropped = await start(true, { wasm: undefined });
  const s5 = await socket(5);
  await s5.welcome("i", ENGINE);
  await vi.waitFor(() => {
    expect(dropped.of("wasm")).toHaveLength(1);
  });
  dropped.send({
    type: "wasm",
    id: dropped.of("wasm")[0]!.id,
    wasm: "http://cdn.test/current.wasm",
  });
  await vi.waitFor(() => {
    expect(releaseFetch).toBeDefined();
  });
  s5.close(1006, "");
  releaseFetch();

  const s6 = await socket(6);
  await s6.serve([], { incarnation: "i", engine: ENGINE });
  await vi.waitFor(() => {
    expect(dropped.connectionLinks().at(-1)).toEqual({
      state: "connected",
      session: undefined,
    });
  });
  expect(fetches).toBe(1);
});

test("mouse tracking transitions notify the page and forward SGR events instead of local scroll", async () => {
  const worker = await start();
  const server = FakeSocket.all[0]!;
  const s = session("s1");
  await server.serve([s]);

  worker.mount(1, "s1");
  const channel = await server.opened("s1");
  bootstrap(server, channel, s, "\x1B[?1000h\x1B[?1006hhello world");

  const mouse = (
    action: "press" | "release" | "motion",
    x: number,
    y: number,
    extra: {
      button?: "left" | "middle" | "right";
      shift?: boolean;
      ctrl?: boolean;
      alt?: boolean;
      anyButtonPressed?: boolean;
    } = {}
  ) => ({
    action,
    ...(extra.button === undefined ? {} : { button: extra.button }),
    x,
    y,
    shift: extra.shift ?? false,
    ctrl: extra.ctrl ?? false,
    alt: extra.alt ?? false,
    anyButtonPressed: extra.anyButtonPressed ?? false,
  });
  const tracking = () =>
    worker.posted
      .filter((m): m is Message<"mouse"> => m.type === "mouse" && m.mount === 1)
      .map((m) => m.tracking);
  const frames = () =>
    worker.posted.filter(
      (m): m is Message<"frame"> => m.type === "frame" && m.mount === 1
    );
  const inputs = () =>
    server.sent
      .filter(
        (f) => f.header.type === FrameType.Input && f.header.channel === channel
      )
      .map((f) => new TextDecoder().decode(f.payload));

  let offset = 0;
  const pushOutput = (text: string) => {
    server.pushRaw(
      encodeFrame(FrameType.Output, channel, output(offset, text))
    );
    offset += new TextEncoder().encode(text).length;
  };

  expect(tracking()).toEqual(["click"]);

  worker.to(1, {
    type: "mouse",
    input: mouse("press", 2.2, 1.4, { button: "left" }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("motion", 3.2, 1.4, {
      button: "left",
      anyButtonPressed: true,
    }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("release", 3.2, 1.4, { button: "left" }),
  });
  await vi.waitFor(() => {
    expect(inputs()).toEqual(["\x1B[<0;3;2M", "\x1B[<0;4;2m"]);
  });

  pushOutput("unchanged");
  expect(tracking()).toEqual(["click"]);

  pushOutput("\x1B[?1002h");
  expect(tracking()).toEqual(["click", "drag"]);

  worker.to(1, {
    type: "mouse",
    input: mouse("press", 1.2, 0.4, { button: "left" }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("motion", 2.2, 0.4, {
      button: "left",
      anyButtonPressed: true,
    }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("motion", 2.9, 0.8, {
      button: "left",
      anyButtonPressed: true,
    }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("motion", 3.1, 0.4, {
      button: "left",
      anyButtonPressed: true,
    }),
  });
  worker.to(1, {
    type: "mouse",
    input: mouse("release", 3.1, 0.4, { button: "left" }),
  });
  await vi.waitFor(() => {
    expect(inputs().slice(2)).toEqual([
      "\x1B[<0;2;1M",
      "\x1B[<32;3;1M",
      "\x1B[<32;4;1M",
      "\x1B[<0;4;1m",
    ]);
  });

  pushOutput("\x1B[?1003h");
  expect(tracking()).toEqual(["click", "drag", "any"]);

  worker.to(1, {
    type: "select",
    action: "press",
    at: { x: 0.2, y: 0.4 },
    time: 100,
  });
  worker.to(1, {
    type: "select",
    action: "drag",
    at: { x: 4.8, y: 0.4 },
    time: 110,
  });
  worker.to(1, {
    type: "select",
    action: "release",
    at: { x: 4.8, y: 0.4 },
    time: 120,
    copy: 1,
  });
  const beforeHover = frames().length;
  worker.to(1, { type: "mouse", input: mouse("motion", 6.2, 0.4) });
  await vi.waitFor(() => {
    expect(inputs().at(-1)).toBe("\x1B[<35;7;1M");
  });
  expect(frames()).toHaveLength(beforeHover);

  worker.to(1, { type: "wheel", rows: 2, cols: -1, at: { x: 4.2, y: 1.4 } });
  await vi.waitFor(() => {
    expect(inputs().at(-1)).toBe("\x1B[<65;5;2M\x1B[<65;5;2M\x1B[<66;5;2M");
  });

  const beforeShiftWheel = inputs().length;
  worker.to(1, {
    type: "wheel",
    rows: -1,
    at: { x: 4.2, y: 1.4 },
    shift: true,
  });
  await Promise.resolve();
  expect(inputs()).toHaveLength(beforeShiftWheel);

  pushOutput("\x1B[?1049h\x1B[?1007h");
  const beforeAltWheel = inputs().length;
  worker.to(1, { type: "wheel", rows: -1, at: { x: 1.2, y: 0.4 } });
  await vi.waitFor(() => {
    expect(inputs().slice(beforeAltWheel)).toEqual(["\x1B[<64;2;1M"]);
  });
  worker.to(1, {
    type: "wheel",
    rows: -1,
    at: { x: 1.2, y: 0.4 },
    shift: true,
  });
  await Promise.resolve();
  expect(inputs().slice(beforeAltWheel)).toEqual(["\x1B[<64;2;1M"]);

  pushOutput("\x1B[?1003l\x1B[?1006l");
  expect(tracking()).toEqual(["click", "drag", "any", "none"]);

  const afterDisable = inputs().length;
  worker.to(1, {
    type: "mouse",
    input: mouse("press", 1.2, 0.4, { button: "left" }),
  });
  await Promise.resolve();
  expect(inputs()).toHaveLength(afterDisable);

  worker.to(1, { type: "wheel", rows: -1, at: { x: 1.2, y: 0.4 } });
  await vi.waitFor(() => {
    expect(inputs().slice(afterDisable)).toEqual(["\x1B[A"]);
  });

  pushOutput("\x1B[?1000h\x1B[?1006h");
  expect(tracking()).toEqual(["click", "drag", "any", "none", "click"]);
  server.push(FrameType.Exited, channel, { seq: 1, offset, exit: { code: 0 } });
  expect(tracking()).toEqual(["click", "drag", "any", "none", "click", "none"]);

  worker.send({ type: "unmount", mount: 1 });
});

test("readOnly mounts suppress mouse tracking notifications and mouse input", async () => {
  const worker = await start();
  const server = FakeSocket.all[0]!;
  const s = session("s1");
  await server.serve([s]);

  worker.mount(1, "s1", { readOnly: true });
  const channel = await server.opened("s1");
  bootstrap(server, channel, s, "\x1B[?1003h\x1B[?1006hreadonly");

  expect(
    worker.posted.filter((m) => m.type === "mouse" && m.mount === 1)
  ).toEqual([]);
  worker.to(1, {
    type: "mouse",
    input: {
      action: "press",
      button: "left",
      x: 1.2,
      y: 0.4,
      shift: false,
      ctrl: false,
      alt: false,
      anyButtonPressed: false,
    },
  });
  worker.to(1, { type: "wheel", rows: 1, at: { x: 1.2, y: 0.4 } });
  expect(server.sent.filter((f) => f.header.type === FrameType.Input)).toEqual(
    []
  );

  worker.send({ type: "unmount", mount: 1 });
});

test.each(["marker", "interrupted marker", "snapshot"])(
  "a scoped mount keeps its %s exit across removal, disconnect and explicit reconnect",
  async (via) => {
    const worker = await start();
    const id = "kept";
    const sessionScoped = ["session-scoped"];
    worker.mount(1, id);
    const first = await socket(0);
    await first.welcome("i", ENGINE, sessionScoped);
    const channel = await first.opened(id);
    bootstrap(first, channel, session(id, { offset: 5 }), "prior");
    worker.to(1, { type: "text", text: "finish" });
    await vi.waitFor(() => {
      expect(channelInputs(first)).toEqual([[channel, "finish"]]);
    });
    first.close();
    let next = await socket(1);
    await next.welcome(via === "snapshot" ? "j" : "i", ENGINE, sessionScoped);
    let reopened = await next.opened(id);
    expect(next.bodies(FrameType.Open)[0]?.body.resume).toEqual({
      incarnation: "i",
      offset: 5,
      marker: 0,
    });
    const exit = { code: 17 };
    const exited = session(id, {
      status: "exited",
      exit,
      offset: 11,
      marker: 1,
    });
    if (via === "snapshot") {
      bootstrap(next, reopened, exited, "final");
    } else {
      const resume = (offset: number) => {
        next.push(FrameType.Attached, reopened, {
          offset,
          marker: 0,
          cols: 10,
          rows: 3,
          session: exited,
        });
        expect(worker.links().at(-1)).toEqual({
          state: "connected",
          session: exited,
        });
      };
      resume(5);
      next.pushRaw(
        encodeFrame(FrameType.Output, reopened, output(5, "\rfinal"))
      );
      if (via === "interrupted marker") {
        next.close();
        next = await socket(2);
        await next.welcome("i", ENGINE, sessionScoped);
        reopened = await next.opened(id);
        expect(next.bodies(FrameType.Open)[0]?.body.resume).toEqual({
          incarnation: "i",
          offset: 11,
          marker: 0,
        });
        resume(11);
      }
      next.push(FrameType.Exited, reopened, { seq: 1, offset: 11, exit });
    }
    const frames = () => worker.of("frame");
    const repaint = () => {
      const count = frames().length;
      worker.to(1, { type: "repaint" });
      expect(frames()).toHaveLength(count + 1);
      return frames().at(-1)!.frame;
    };
    const final = repaint();
    expect(final.full).toBe(true);
    const { cells } = final.lines[0]!;
    expect(
      Array.from({ length: 5 }, (_, x) => packedText(cells, x)).join("")
    ).toBe("final");
    const links = worker.links();
    expect(links.at(-1)).toEqual({
      state: "ended",
      reason: "exited",
      exit,
      retry: false,
    });
    next.push(FrameType.Closed, reopened, { reason: "removed" });
    next.close();
    expect(worker.connectionLinks().at(-1)).toEqual({
      state: "ended",
      reason: "closed",
      retry: false,
    });
    expect(repaint()).toEqual(final);

    worker.send({ type: "reconnect" });
    const another = await socket(via === "interrupted marker" ? 3 : 2);
    await another.welcome("k", ENGINE, sessionScoped);
    await vi.waitFor(() => {
      expect(worker.connectionLinks().at(-1)?.state).toBe("connected");
    });
    expect(another.bodies(FrameType.Open)).toEqual([]);
    expect(worker.links()).toEqual(links);
    expect(repaint()).toEqual(final);
    worker.to(1, { type: "detach" });
    const count = frames().length;
    worker.to(1, { type: "repaint" });
    expect(frames()).toHaveLength(count);
    worker.to(1, { type: "attach", session: id });
    await another.opened(id);
    expect(another.bodies(FrameType.Open)[0]?.body.resume).toBeUndefined();
  }
);

test.each([false, true])(
  "only active writable mounts report; RESIZED alone changes the live grid (read-only: %s)",
  async (readOnly) => {
    const worker = await start();
    const server = await socket(0);
    await server.serve([session("s")]);
    for (const active of [false, true]) {
      worker.mount(1, "s", { active, readOnly });
      const channel = await server.opened("s");
      const opened = server.bodies(FrameType.Open).at(-1)!;
      expect(opened.body).toEqual({
        session: "s",
        ...(readOnly && { read_only: true }),
        ...(active &&
          !readOnly && { viewport: { cols: 80, rows: 24 }, profile: {} }),
      });
      const cursor = browser.profiles[0]!.frame.cursor.color;
      const fallback = browser.profiles[1]!.frame.cursor.color;
      bootstrap(server, channel, session("s"), "hello", cursor);
      const size = { cols: 60, rows: 25, cell_width: 5, cell_height: 9 };
      const profile = { fg: "#dbccaa", bg: "#102030", scheme: "dark" } as const;
      const sent = () =>
        server.bodies(FrameType.Viewport).filter((f) => f.channel === channel);
      const frame = () => worker.of("frame").at(-1)!.frame;
      expect(frame().cursor?.color).toBe(
        active && !readOnly ? fallback : cursor
      );
      worker.to(1, { type: "viewport", size, profile, active: !active });
      expect(frame()).toMatchObject({
        cols: 10,
        rows: 3,
        background: 0x10_20_30,
        foreground: 0xdb_cc_aa,
        cursor: { color: readOnly ? cursor : fallback },
      });
      const reported =
        !active && !readOnly ? [{ channel, body: { ...size, profile } }] : [];
      expect(sent()).toEqual(reported);
      server.push(FrameType.Resized, channel, {
        seq: 1,
        offset: 0,
        cols: 12,
        rows: 4,
      });
      expect(frame()).toMatchObject({
        cols: 12,
        rows: 4,
        background: 0x10_20_30,
      });
      worker.to(1, { type: "text", text: "x" });
      await Promise.resolve();
      expect(sent()).toEqual([...reported, ...reported]);
      const input = channelInputs(server).filter(([ch]) => ch === channel);
      expect(input).toEqual(readOnly ? [] : [[channel, "x"]]);
      worker.send({ type: "unmount", mount: 1 });
    }
  }
);

async function openTrace(index: number, incarnation: string) {
  const server = await socket(index);
  await server.welcome(incarnation, ENGINE, ["session-scoped"]);
  const channel = await server.opened("s");
  return { server, channel };
}

async function reconnectTrace(
  previous: FakeSocket,
  incarnation: string,
  expected: typeof browser.offer | null
) {
  const index = FakeSocket.all.length;
  previous.close();
  const next = await openTrace(index, incarnation);
  expect(next.server.bodies(FrameType.Open)[0]!.body.resume).toEqual(
    expected ?? undefined
  );
  return next;
}

async function startTrace() {
  const worker = await start();
  worker.mount(1, "s", { active: false });
  const { server, channel } = await openTrace(0, browser.server);
  const { text, ...cut } = browser.snapshot;
  const snapshot = startSnapshot(server, channel, session("s", cut), text);
  for (const part of [snapshot.subarray(0, 4), snapshot.subarray(4)]) {
    server.pushRaw(encodeFrame(FrameType.Snapshot, channel, part));
  }
  server.pushRaw(
    encodeFrame(FrameType.SnapshotReady, channel, new Uint8Array())
  );
  server.pushRaw(encodeFrame(FrameType.SnapshotEnd, channel, new Uint8Array()));

  const line = () => {
    worker.to(1, { type: "repaint" });
    const { cols, lines } = worker.of("frame").at(-1)!.frame;
    return Array.from({ length: cols }, (_, x) =>
      packedText(lines[0]!.cells, x)
    ).join("");
  };
  const stream = (
    peer: FakeSocket,
    id: number,
    batch: typeof browser.output
  ) => {
    for (const payload of batch.payloads) {
      peer.pushRaw(encodeFrame(FrameType.Output, id, Uint8Array.from(payload)));
    }
    expect(line()).toBe(batch.line);
  };
  stream(server, channel, browser.output);
  return { worker, server, channel, line, stream };
}

test("Lean: resume at the first unread byte and keep the cursor after refused input", async () => {
  const { worker, server: first, stream } = await startTrace();
  const { server, channel } = await reconnectTrace(
    first,
    browser.server,
    browser.offer
  );
  const { resume } = browser;
  server.push(FrameType.Attached, channel, {
    ...resume.attached,
    cols: 10,
    rows: 3,
    session: session("s", resume.attached),
  });
  stream(server, channel, resume.output);
  const before = server.sent.length;
  worker.to(1, {
    type: "viewport",
    size: resume.size,
    profile: {},
    active: true,
  });
  worker.to(1, { type: "key", input: key(resume.code, { key: resume.key }) });
  await vi.waitFor(() => {
    expect(
      server.sent.slice(before).map((f) => [f.header.type, f.header.channel])
    ).toEqual(resume.sent.map((type) => [type, channel]));
  });
  expect(server.bodies(FrameType.Viewport)[0]!.body).toEqual(resume.viewport);
  expect([...server.sent.at(-1)!.payload]).toEqual(resume.input);
  server.push(FrameType.Error, channel, resume.overflow);
  await reconnectTrace(server, browser.server, resume.next);
});

test("Lean: a restart replaces the screen and its cursor together", async () => {
  const { server: first, line } = await startTrace();
  const { restart } = browser;
  const { server, channel } = await reconnectTrace(
    first,
    restart.server,
    browser.offer
  );
  const { text, ...cut } = restart.snapshot;
  bootstrap(
    server,
    channel,
    session("s", { ...cut, status: "restored" }),
    text
  );
  expect(line()).toBe(text);
  await reconnectTrace(server, restart.server, restart.next);
});

test("Lean: a disconnect after GAP cannot resume the discarded screen", async () => {
  const { server, channel } = await startTrace();
  const { recovery } = browser;
  server.push(FrameType.Gap, channel, recovery.gap);
  await reconnectTrace(server, browser.server, recovery.interrupted);
});

test("Lean: resume from the replacement snapshot after GAP", async () => {
  const { server, channel, line } = await startTrace();
  const { recovery } = browser;
  server.push(FrameType.Gap, channel, recovery.gap);
  const { text, ...cut } = recovery.snapshot;
  bootstrap(server, channel, session("s", cut), text);
  expect(line()).toBe(text);
  await reconnectTrace(server, browser.server, recovery.next);
});

test("Lean: too_slow interrupts a GAP bootstrap and reopens without a cursor", async () => {
  const { server, worker, channel } = await startTrace();
  const { recovery } = browser;
  server.push(FrameType.Gap, channel, recovery.gap);
  const { text, ...cut } = recovery.snapshot;
  startSnapshot(server, channel, session("s", cut), text);
  server.push(FrameType.Error, channel, recovery.error);
  expect(worker.links().at(-1)).toMatchObject({
    code: recovery.error.code,
    retry: recovery.retry,
  });
  await vi.waitFor(() => {
    expect(server.bodies(FrameType.Open)).toHaveLength(2);
  });
  expect(server.bodies(FrameType.Open)[1]!.body.resume).toEqual(
    recovery.reopen ?? undefined
  );
});

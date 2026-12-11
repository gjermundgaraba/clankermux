import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { afterEach, beforeEach, expect, test, vi } from "vitest";

import { ENGINE } from "../../src/engine/index.ts";
import { type Frame, FrameType, type Session, encodeFrame, parseFrame } from "../../src/proto/index.ts";

import { ClientError, type EventGap, type Link, type SocketClose, connect } from "../../src/client/index.ts";
import { type ToPage, type ToWorker, type WorkerPort, runWorker } from "../../src/client/worker.ts";
import { alternateEngine, wasmWithEngine, welcome } from "./bodies.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
const wasm = readFileSync(`${here}../../ghostty-vt.wasm`);
const ALT_ENGINE = alternateEngine();
const altWasm = wasmWithEngine(wasm, ALT_ENGINE);

class FakeSocket {
  static all: FakeSocket[] = [];
  binaryType = "";
  onopen: (() => void) | null = null;
  onmessage: ((e: { data: ArrayBuffer }) => void) | null = null;
  onerror: (() => void) | null = null;
  onclose: ((e?: { code: number; reason: string }) => void) | null = null;
  sent: Frame[] = [];
  closed = false;

  constructor(readonly url: string) {
    FakeSocket.all.push(this);
    queueMicrotask(() => {
      if (!this.closed) this.onopen?.();
    });
  }

  send(bytes: Uint8Array): void {
    this.sent.push(parseFrame(bytes, 1 << 20));
  }

  close(code?: number, reason = ""): void {
    if (this.closed) return;
    this.closed = true;
    this.onclose?.(code === undefined ? undefined : { code, reason });
  }

  push(type: FrameType, channel: number, body: unknown): void {
    const bytes = encodeFrame(type, channel, new TextEncoder().encode(JSON.stringify(body)));
    this.onmessage?.({ data: bytes.slice().buffer });
  }

  bodies(type: FrameType): { channel: number; body: Record<string, unknown> }[] {
    return this.sent
      .filter((f) => f.header.type === type)
      .map((f) => ({ channel: f.header.channel, body: JSON.parse(new TextDecoder().decode(f.payload)) }));
  }

  async request(method: string, after = 0): Promise<{ id: number; params: Record<string, unknown> }> {
    let found: { id: number; params: Record<string, unknown> } | undefined;
    await vi.waitFor(() => {
      found = this.bodies(FrameType.Request)
        .map((r) => r.body as { id: number; method: string; params: Record<string, unknown> })
        .find((r) => r.method === method && r.id > after);
      expect(found).toBeDefined();
    });
    return found!;
  }

  async serve(
    sessions: Session[] = [],
    { incarnation = "i", latest = 0, gap = false, engine }: { incarnation?: string; latest?: number; gap?: boolean; engine?: string } = {},
  ): Promise<void> {
    await vi.waitFor(() => expect(this.bodies(FrameType.Hello)).toHaveLength(1));
    this.push(FrameType.Welcome, 0, welcome(incarnation, engine));
    const subscribe = await this.request("subscribe");
    const result =
      subscribe.params.after === undefined ? { sessions, oldest: 1, latest } : { oldest: 1, latest, gap };
    this.push(FrameType.Reply, 0, { id: subscribe.id, result });
    if (subscribe.params.after !== undefined && gap) {
      const list = await this.request("list", subscribe.id);
      this.push(FrameType.Reply, 0, { id: list.id, result: { sessions } });
    }
  }
}

function fakeWorker(): Worker {
  let terminated = false;
  const worker = {
    onmessage: null as ((e: MessageEvent<ToPage>) => void) | null,
    onerror: null as ((e: ErrorEvent) => void) | null,
    postMessage: (message: ToWorker) => {
      if (terminated) return;
      queueMicrotask(() => {
        if (!terminated) port.onmessage?.({ data: structuredClone(message) } as MessageEvent<ToWorker>);
      });
    },
    terminate: () => {
      terminated = true;
    },
  };
  const port: WorkerPort = {
    postMessage: (message: ToPage, options?: StructuredSerializeOptions) => {
      if (terminated) return;
      const cloned = structuredClone(message, options);
      queueMicrotask(() => {
        if (!terminated) worker.onmessage?.({ data: cloned } as MessageEvent<ToPage>);
      });
    },
    onmessage: null,
  };
  runWorker(port);
  return worker as unknown as Worker;
}

async function socket(index: number): Promise<FakeSocket> {
  await vi.waitFor(() => expect(FakeSocket.all.length).toBeGreaterThan(index), { timeout: 5000 });
  return FakeSocket.all[index]!;
}

beforeEach(() => {
  FakeSocket.all = [];
  vi.stubGlobal("WebSocket", FakeSocket);
  vi.stubGlobal("fetch", async () => ({ arrayBuffer: async () => wasm }));
  vi.stubGlobal("location", { href: "http://page.test/" });
});

afterEach(() => {
  vi.unstubAllGlobals();
});

test("onLink reports close codes, 4xxx stops retrying by default, and reconnect() resolves a fresh dynamic URL", async () => {
  let ticket = 0;
  const client = await connect({
    url: async () => `wss://proxy.test/?ticket=${++ticket}`,
    worker: fakeWorker(),
    wasm: "./ghostty-vt.wasm",
  });
  const links: Link[] = [];
  client.onLink((link) => links.push(link));

  const first = await socket(0);
  expect(first.url).toBe("wss://proxy.test/?ticket=1");
  await first.serve();
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  first.close(1006, "");
  const second = await socket(1);
  expect(second.url).toBe("wss://proxy.test/?ticket=2");
  expect(links).toContainEqual<Link>({
    state: "ended",
    reason: "closed",
    close: { code: 1006, reason: "" },
    retry: true,
  });
  await second.serve();
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  const pending = client.list();
  await second.request("list");
  second.close(4001, "signed out");
  await expect(pending).rejects.toSatisfy(
    (err: unknown) =>
      err instanceof ClientError &&
      err.kind === "closed" &&
      err.close?.code === 4001 &&
      err.close.reason === "signed out",
  );
  await vi.waitFor(() =>
    expect(links.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "closed",
      close: { code: 4001, reason: "signed out" },
      retry: false,
    }),
  );

  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(2);
  expect(ticket).toBe(2);

  client.reconnect();
  const third = await socket(2);
  expect(third.url).toBe("wss://proxy.test/?ticket=3");
  await third.serve();
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));
  client.close();
});

test("shouldReconnect overrides default close handling for live and pre-WELCOME closes, and stops if it throws", async () => {
  const seen: { close: SocketClose; attempt: number }[] = [];
  const client = await connect({
    url: "wss://proxy.test/",
    worker: fakeWorker(),
    wasm: "./ghostty-vt.wasm",
    shouldReconnect: async (close, attempt) => {
      seen.push({ close, attempt });
      if (close.code === 4002) return true;
      return attempt < 2;
    },
  });
  const links: Link[] = [];
  client.onLink((link) => links.push(link));

  const first = await socket(0);
  await first.serve();
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  first.close(4002, "expired ticket");
  const second = await socket(1);
  await vi.waitFor(() => expect(second.bodies(FrameType.Hello)).toHaveLength(1));
  second.close(1006, "");

  const third = await socket(2);
  await vi.waitFor(() => expect(third.bodies(FrameType.Hello)).toHaveLength(1));
  third.close(1006, "");

  await vi.waitFor(() =>
    expect(links.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "closed",
      close: { code: 1006, reason: "" },
      retry: false,
    }),
  );
  expect(seen).toEqual([
    { close: { code: 4002, reason: "expired ticket" }, attempt: 0 },
    { close: { code: 1006, reason: "" }, attempt: 1 },
    { close: { code: 1006, reason: "" }, attempt: 2 },
  ]);
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(3);
  client.close();

  const throwing = await connect({
    url: "wss://proxy.test/",
    worker: fakeWorker(),
    wasm: "./ghostty-vt.wasm",
    shouldReconnect: () => {
      throw new Error("policy exploded");
    },
  });
  const throwingLinks: Link[] = [];
  throwing.onLink((link) => throwingLinks.push(link));
  const fourth = await socket(3);
  await fourth.serve();
  fourth.close(1006, "");
  await vi.waitFor(() =>
    expect(throwingLinks.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "closed",
      close: { code: 1006, reason: "" },
      retry: false,
    }),
  );
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(4);
  throwing.close();
});

test("dynamic url rejection ends the link without retrying until reconnect() is called", async () => {
  let nextUrl: () => Promise<string> = async () => {
    throw new Error("ticket endpoint 401");
  };
  const client = await connect({
    url: () => nextUrl(),
    worker: fakeWorker(),
    wasm: "./ghostty-vt.wasm",
  });
  const links: Link[] = [];
  client.onLink((link) => links.push(link));

  await vi.waitFor(() =>
    expect(links.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "error",
      message: "ticket endpoint 401",
      retry: false,
    }),
  );
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(0);

  nextUrl = async () => "wss://proxy.test/?ticket=fresh";
  client.reconnect();
  const first = await socket(0);
  expect(first.url).toBe("wss://proxy.test/?ticket=fresh");
  await first.serve();
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));
  client.close();
});

test("reconnect() while connected switches to an updated upstream URL cleanly", async () => {
  let upstream = "wss://sandbox-a.test/";
  const client = await connect({
    url: () => upstream,
    worker: fakeWorker(),
    wasm: "./ghostty-vt.wasm",
  });
  const links: Link[] = [];
  const gaps: EventGap[] = [];
  client.onLink((link) => links.push(link));
  client.onEvent((e) => {
    if (e.event === "gap") gaps.push(e);
  });

  const first = await socket(0);
  expect(first.url).toBe("wss://sandbox-a.test/");
  await first.serve([], { incarnation: "a", latest: 1 });
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  upstream = "wss://sandbox-b.test/";
  client.reconnect();
  const second = await socket(1);
  expect(first.closed).toBe(true);
  expect(second.url).toBe("wss://sandbox-b.test/");
  await second.serve([], { incarnation: "b", latest: 0, gap: true });
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));
  expect(gaps).toEqual([{ event: "gap", incarnation: "b" }]);
  client.close();
});

test("connect() resolves ghostty-vt.wasm from WELCOME.engine across servers running different engine versions", async () => {
  const fetched: string[] = [];
  vi.stubGlobal("fetch", async (url: string) => {
    fetched.push(url);
    if (url === "http://page.test/wasm/current.wasm") return { ok: true, status: 200, arrayBuffer: async () => wasm };
    if (url === "http://page.test/wasm/alt.wasm") return { ok: true, status: 200, arrayBuffer: async () => altWasm };
    return { ok: false, status: 404, arrayBuffer: async () => new ArrayBuffer(0) };
  });

  let upstream = "wss://server-current.test/";
  const resolvedEngines: string[] = [];
  const client = await connect({
    url: () => upstream,
    worker: fakeWorker(),
    wasm: async (engine) => {
      resolvedEngines.push(engine);
      if (engine === ENGINE) return "/wasm/current.wasm";
      if (engine === ALT_ENGINE) return "/wasm/alt.wasm";
      return undefined;
    },
  });
  const links: Link[] = [];
  client.onLink((link) => links.push(link));

  const first = await socket(0);
  await first.serve([], { incarnation: "cur", engine: ENGINE });
  expect(first.bodies(FrameType.Hello)[0]!.body.engine).toBe(ENGINE);
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  upstream = "wss://server-alt.test/";
  client.reconnect();

  const probe = await socket(1);
  expect(probe.url).toBe("wss://server-alt.test/");
  await vi.waitFor(() => expect(probe.bodies(FrameType.Hello)).toHaveLength(1));
  expect(probe.bodies(FrameType.Hello)[0]!.body.engine).toBe(ENGINE);
  probe.push(FrameType.Welcome, 0, welcome("alt", ALT_ENGINE));

  const matched = await socket(2);
  expect(probe.closed).toBe(true);
  expect(matched.url).toBe("wss://server-alt.test/");
  await matched.serve([], { incarnation: "alt", latest: 0, gap: true, engine: ALT_ENGINE });
  expect(matched.bodies(FrameType.Hello)[0]!.body.engine).toBe(ALT_ENGINE);
  await vi.waitFor(() => expect(links.at(-1)).toEqual({ state: "connected", session: undefined }));

  expect(resolvedEngines).toEqual([ENGINE, ALT_ENGINE]);
  expect(fetched).toEqual(["http://page.test/wasm/current.wasm", "http://page.test/wasm/alt.wasm"]);
  client.close();
});

test("connect() ends with engine_mismatch when dynamic wasm provides no matching binary or throws", async () => {
  vi.stubGlobal("fetch", async () => ({ ok: true, status: 200, arrayBuffer: async () => wasm }));

  const unsupported = await connect({
    url: "wss://server-old.test/",
    worker: fakeWorker(),
    wasm: (engine) => (engine === ENGINE ? "./ghostty-vt.wasm" : undefined),
  });
  const unsupportedLinks: Link[] = [];
  unsupported.onLink((link) => unsupportedLinks.push(link));
  const s0 = await socket(0);
  await vi.waitFor(() => expect(s0.bodies(FrameType.Hello)).toHaveLength(1));
  s0.push(FrameType.Welcome, 0, welcome("old", "ghostty-vt@0.0.1"));
  await vi.waitFor(() =>
    expect(unsupportedLinks.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: "no ghostty-vt.wasm provided for engine ghostty-vt@0.0.1",
      retry: false,
    }),
  );
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(1);
  unsupported.close();

  const mismatched = await connect({
    url: "wss://server-alt.test/",
    worker: fakeWorker(),
    wasm: () => "./ghostty-vt.wasm",
  });
  const mismatchedLinks: Link[] = [];
  mismatched.onLink((link) => mismatchedLinks.push(link));
  const s1 = await socket(1);
  await vi.waitFor(() => expect(s1.bodies(FrameType.Hello)).toHaveLength(1));
  s1.push(FrameType.Welcome, 0, welcome("alt", ALT_ENGINE));
  await vi.waitFor(() =>
    expect(mismatchedLinks.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: `loaded wasm engine ${ENGINE} does not match server engine ${ALT_ENGINE}`,
      retry: false,
    }),
  );
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(2);
  mismatched.close();

  const throwing = await connect({
    url: "wss://server-err.test/",
    worker: fakeWorker(),
    wasm: () => {
      throw new Error("manifest lookup failed");
    },
  });
  const throwingLinks: Link[] = [];
  throwing.onLink((link) => throwingLinks.push(link));
  const s2 = await socket(2);
  await vi.waitFor(() => expect(s2.bodies(FrameType.Hello)).toHaveLength(1));
  s2.push(FrameType.Welcome, 0, welcome("err", ALT_ENGINE));
  await vi.waitFor(() =>
    expect(throwingLinks.at(-1)).toEqual<Link>({
      state: "ended",
      reason: "engine_mismatch",
      code: "engine_mismatch",
      message: "manifest lookup failed",
      retry: false,
    }),
  );
  await new Promise((resolve) => setTimeout(resolve, 400));
  expect(FakeSocket.all).toHaveLength(3);
  throwing.close();
});

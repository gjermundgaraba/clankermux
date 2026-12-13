import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { afterAll, beforeAll, expect, test } from "vitest";
import { WebSocket } from "ws";

import { Attachment } from "../../src/client/attachment.ts";
import type { Action } from "../../src/client/attachment.ts";
import { Connection, hello } from "../../src/client/connection.ts";
import type { SocketClose, Transport } from "../../src/client/connection.ts";
import { UnixSocketTransport } from "../../src/control/index.ts";
import { ENGINE, Engine } from "../../src/engine/index.ts";
import { FrameType } from "../../src/proto/index.ts";
import type { Event, Frame, Read, Session } from "../../src/proto/index.ts";
import { serve } from "./server.ts";
import type { Served } from "./server.ts";

const here = fileURLToPath(new URL(".", import.meta.url));

class WsTransport implements Transport {
  onMessage: ((bytes: Uint8Array) => void) | undefined;
  onClose: ((close?: SocketClose) => void) | undefined;

  private readonly ws: WebSocket;
  constructor(ws: WebSocket) {
    this.ws = ws;

    ws.on("message", (data: Buffer) => this.onMessage?.(new Uint8Array(data)));
    ws.on("close", (code: number, reason: Buffer) =>
      this.onClose?.({ code, reason: reason.toString() })
    );
    ws.on("error", () => {});
  }

  static connect(url: string, origin: string): Promise<WsTransport> {
    return new Promise((resolve, reject) => {
      const ws = new WebSocket(url, { origin, rejectUnauthorized: false });
      ws.once("open", () => {
        resolve(new WsTransport(ws));
      });
      ws.once("error", reject);
    });
  }

  send(bytes: Uint8Array): void {
    this.ws.send(bytes);
  }

  close(): void {
    this.ws.close();
  }
}

let served: Served;
let engine: Engine;

const ORIGIN = "http://page.test";

beforeAll(async () => {
  engine = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
  served = await serve({ origin: ORIGIN });
});

afterAll(() => served?.stop());

async function connect(): Promise<Connection> {
  return await Connection.connect(
    await UnixSocketTransport.connect(served.socket),
    hello("test", ENGINE)
  );
}

function attach(
  conn: Connection,
  a: Attachment,
  open: unknown
): { frames: Frame[]; wake: () => Promise<void> } {
  const frames: Frame[] = [];
  let notify: (() => void) | undefined;
  a.open(conn.welcome);
  conn.open(1, open, (f) => {
    frames.push(f);
    notify?.();
  });
  return {
    frames,
    wake: () =>
      new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          reject(new Error("no frame within 5 s"));
        }, 5000);
        notify = () => {
          clearTimeout(timer);
          resolve();
        };
      }),
  };
}

async function drive(
  a: Attachment,
  queue: { frames: Frame[]; wake: () => Promise<void> },
  done: (actions: Action[]) => boolean
): Promise<Action[]> {
  const all: Action[] = [];
  for (;;) {
    while (queue.frames.length > 0) {
      all.push(...a.handle(queue.frames.shift()!));
      if (done(all)) {
        return all;
      }
    }
    await queue.wake();
  }
}

const screen = (a: Attachment) => a.term()!.formatPlain().trimEnd();

test("bootstraps, streams, resumes and sees the exit", async () => {
  const conn = await connect();
  expect(conn.welcome.engine).toBe(ENGINE);
  const session = await conn.call<Session>("create", {
    argv: ["/bin/cat"],
    cols: 20,
    rows: 5,
  });
  await conn.call("send", { session: session.id, data: btoa("one\n") });
  for (const deadline = Date.now() + 5000; ;) {
    const read = await conn.call<Read>("read", { session: session.id });
    if (read.text.includes("one\none")) {
      break;
    }
    if (Date.now() > deadline) {
      throw new Error(`echo not seen: ${JSON.stringify(read.text)}`);
    }
    await new Promise((resolve) => {
      setTimeout(resolve, 10);
    });
  }

  const a = new Attachment(engine);
  const open = { session: session.id, viewport: { cols: 20, rows: 5 } };
  let queue = attach(conn, a, open);
  let actions = await drive(a, queue, () => a.resume() !== undefined);
  expect(actions).toEqual([{ type: "screen" }]);
  expect(screen(a)).toBe("one\none");
  expect(a.session!.id).toBe(session.id);

  conn.send(FrameType.Input, 1, new TextEncoder().encode("two\n"));
  await drive(a, queue, () => screen(a).includes("two\ntwo"));
  const cursor = a.resume()!;
  expect(cursor.offset).toBeGreaterThan(0);

  conn.close();
  const again = await connect();
  queue = attach(again, a, { ...open, resume: cursor });
  actions = await drive(a, queue, () => a.resume() !== undefined);
  expect(actions).toEqual([{ type: "resumed" }]);
  expect(screen(a)).toBe("one\none\ntwo\ntwo");

  const events: Event[] = [];
  again.onEvent = (e) => {
    events.push(e);
  };
  await again.call("subscribe", {});
  again.sendJson(FrameType.Viewport, 1, { cols: 30, rows: 6 });
  actions = await drive(a, queue, (all) =>
    all.some((x) => x.type === "resized")
  );
  expect(actions).toContainEqual({ type: "resized", cols: 30, rows: 6 });
  expect(a.term()!.cols).toBe(30);
  await again.call("signal", { session: session.id, signal: "KILL" });
  actions = await drive(a, queue, () => a.ended());
  expect(actions.at(-1)).toEqual({ type: "exited", exit: { signal: "KILL" } });
  for (
    let i = 0;
    i < 100 && !events.some((e) => e.event === "session_exited");
    i++
  ) {
    await new Promise((resolve) => {
      setTimeout(resolve, 10);
    });
  }
  expect(
    events.some(
      (e) => e.event === "session_exited" && e.session.id === session.id
    )
  ).toBe(true);

  await expect(
    again.call("inspect", { session: "nope" })
  ).rejects.toMatchObject({
    server: { code: "no_such_session" },
  });
  const ended = new Promise((resolve) => {
    again.onEnd = resolve;
  });
  again.sendJson(FrameType.Hello, 0, hello("test"));
  await expect(ended).resolves.toMatchObject({
    kind: "server",
    server: { code: "protocol_error" },
  });
  a.free();
});

test("the TLS WebSocket carrier checks the origin and carries one frame per message", async () => {
  await expect(
    WsTransport.connect(served.wsUrl!, "http://elsewhere.test")
  ).rejects.toThrow(/403/u);
  const conn = await Connection.connect(
    await WsTransport.connect(served.wsUrl!, ORIGIN),
    hello("test", ENGINE)
  );
  expect(conn.welcome.engine).toBe(ENGINE);
  const session = await conn.call<Session>("create", {
    argv: ["/bin/cat"],
    cols: 20,
    rows: 5,
  });
  const a = new Attachment(engine);
  const queue = attach(conn, a, {
    session: session.id,
    viewport: { cols: 20, rows: 5 },
  });
  await drive(a, queue, (actions) => actions.some((x) => x.type === "screen"));
  conn.send(FrameType.Input, 1, new TextEncoder().encode("over wss\n"));
  await drive(a, queue, () => screen(a).includes("over wss\nover wss"));
  const read = await conn.call<Read>("read", { session: session.id });
  expect(read.text).toContain("over wss");
  conn.close();
}, 20_000);

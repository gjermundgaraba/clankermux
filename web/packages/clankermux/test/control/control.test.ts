import { EventEmitter } from "node:events";

import type {
  ClientError,
  ControlClient,
  Event,
  Transport,
} from "@gjermundgaraba/clankermux/control";
import {
  Connection,
  UnixSocketTransport,
  connectControl,
} from "@gjermundgaraba/clankermux/control";
import {
  FrameType,
  encodeFrame,
  parseFrame,
} from "@gjermundgaraba/clankermux/proto";
import type { Frame } from "@gjermundgaraba/clankermux/proto";
import { expect, test, vi } from "vitest";

import { session, welcome } from "../client/bodies.ts";

class FakeTransport implements Transport {
  sent: Frame[] = [];
  closed = false;
  closeSynchronously = true;
  onMessage: ((bytes: Uint8Array) => void) | undefined;
  onClose: (() => void) | undefined;

  send(bytes: Uint8Array): void {
    this.sent.push(parseFrame(bytes, 1 << 20));
  }

  close(): void {
    this.closed = true;
    if (this.closeSynchronously) {
      this.onClose?.();
    }
  }

  push(type: FrameType, channel: number, body: unknown): void {
    this.onMessage?.(
      encodeFrame(type, channel, new TextEncoder().encode(JSON.stringify(body)))
    );
  }

  json(frame: Frame): Record<string, unknown> {
    return JSON.parse(new TextDecoder().decode(frame.payload)) as Record<
      string,
      unknown
    >;
  }

  requests(): {
    id: number;
    method: string;
    params: Record<string, unknown>;
  }[] {
    return this.sent
      .filter((f) => f.header.type === FrameType.Request)
      .map(
        (f) =>
          this.json(f) as {
            id: number;
            method: string;
            params: Record<string, unknown>;
          }
      );
  }
}

class FakeByteSocket extends EventEmitter {
  written: Uint8Array[] = [];
  destroyed = false;

  write(data: Uint8Array): boolean {
    this.written.push(new Uint8Array(data));
    return true;
  }

  destroy(): void {
    if (this.destroyed) {
      return;
    }
    this.destroyed = true;
    this.emit("close");
  }
}

async function open(options?: {
  client?: { name: string; version: string };
}): Promise<[FakeTransport, ControlClient]> {
  const fake = new FakeTransport();
  const connecting = connectControl(fake, options);
  expect(fake.sent).toHaveLength(1);
  expect(fake.sent[0]!.header.type).toBe(FrameType.Hello);
  fake.push(FrameType.Welcome, 0, welcome("inc-1"));
  return [fake, await connecting];
}

test("connectControl sends HELLO without engine and exposes welcome", async () => {
  const [fake, client] = await open();
  const body = fake.json(fake.sent[0]!);
  expect(body).toMatchObject({
    version: 2,
    client: { name: "clankermux-control" },
    capabilities: [],
  });
  expect("engine" in body).toBe(false);
  expect(client.welcome.incarnation).toBe("inc-1");
  expect(client.connection).toBeInstanceOf(Connection);

  const [customFake] = await open({
    client: { name: "bot", version: "1.2.3" },
  });
  expect(customFake.json(customFake.sent[0]!).client).toEqual({
    name: "bot",
    version: "1.2.3",
  });
  expect("engine" in customFake.json(customFake.sent[0]!)).toBe(false);
});

test("control methods send the protocol requests and decode results", async () => {
  const [fake, client] = await open();
  const answer = (result: unknown) => {
    const req = fake.requests().at(-1)!;
    fake.push(FrameType.Reply, 0, { id: req.id, result });
    return req;
  };

  const describeAll = client.describe();
  expect(
    answer({
      protocol: 2,
      version: "0",
      methods: [],
      events: [],
      frames: [],
      errors: [],
      $defs: {},
    })
  ).toMatchObject({
    method: "describe",
    params: {},
  });
  await expect(describeAll).resolves.toMatchObject({ protocol: 2 });

  const describeOne = client.describe("wait");
  expect(
    answer({ protocol: 2, version: "0", method: { name: "wait" }, $defs: {} })
  ).toMatchObject({
    method: "describe",
    params: { method: "wait" },
  });
  await expect(describeOne).resolves.toMatchObject({
    method: { name: "wait" },
  });

  const created = client.create({
    argv: ["/bin/sh"],
    label: "work",
    on_exit: "keep",
  });
  expect(answer(session("s1", { label: "work" }))).toMatchObject({
    method: "create",
    params: { argv: ["/bin/sh"], label: "work", on_exit: "keep" },
  });
  await expect(created).resolves.toMatchObject({ id: "s1", label: "work" });

  const paged = client.sessions();
  await vi.waitFor(() => {
    expect(fake.requests().at(-1)?.method).toBe("list");
  });
  expect(answer({ sessions: [session("s1")], next: "s1" }).params).toEqual({});
  await vi.waitFor(() => {
    expect(fake.requests().at(-1)?.params).toEqual({ after: "s1" });
  });
  answer({ sessions: [session("s2")] });
  await expect(paged).resolves.toEqual([session("s1"), session("s2")]);

  const inspected = client.inspect("s1");
  expect(answer(session("s1"))).toMatchObject({
    method: "inspect",
    params: { session: "s1" },
  });
  await expect(inspected).resolves.toEqual(session("s1"));

  const labeled = client.label("s1", "renamed");
  expect(answer(session("s1", { label: "renamed" }))).toMatchObject({
    method: "label",
    params: { session: "s1", label: "renamed" },
  });
  await expect(labeled).resolves.toMatchObject({ label: "renamed" });

  const previous = { session: "s2" };
  const sent = client.send("s1", { ...previous, text: "hi" });
  expect(answer({ at: { offset: 4, marker: 0 } })).toMatchObject({
    method: "send",
    params: { session: "s1", text: "hi" },
  });
  await sent;

  const resized = client.resize("s1", {
    ...previous,
    cols: 100,
    rows: 40,
    policy: "fixed",
  });
  expect(answer({})).toMatchObject({
    method: "resize",
    params: { session: "s1", cols: 100, rows: 40, policy: "fixed" },
  });
  await expect(resized).resolves.toBeUndefined();

  const read = client.read("s1", {
    ...previous,
    scope: "history",
    format: "vt",
  });
  expect(
    answer({ text: "hi", cols: 10, rows: 3, offset: 2, status: "running" })
  ).toMatchObject({
    method: "read",
    params: { session: "s1", scope: "history", format: "vt" },
  });
  await expect(read).resolves.toMatchObject({ text: "hi" });

  const page = { ...previous, after: 0, max_bytes: 64 };
  const tailed = client.tail("s1", 4, page);
  expect(
    answer({ text: "ok", start_offset: 4, next_offset: 6, complete: true })
  ).toMatchObject({
    method: "tail",
    params: { session: "s1", after: 4, max_bytes: 64 },
  });
  await expect(tailed).resolves.toMatchObject({ next_offset: 6 });

  const acked = client.ack("s1", ["r1"]);
  expect(answer({ record_ids: ["r1"] })).toMatchObject({
    method: "ack",
    params: { session: "s1", record_ids: ["r1"] },
  });
  await expect(acked).resolves.toEqual({ record_ids: ["r1"] });

  const detached = client.detach("s1", 7, "bye");
  expect(answer({})).toMatchObject({
    method: "detach",
    params: { session: "s1", channel: 7, reason: "bye" },
  });
  await expect(detached).resolves.toBeUndefined();

  const signalled = client.signal("s1", "TERM");
  expect(answer({})).toMatchObject({
    method: "signal",
    params: { session: "s1", signal: "TERM" },
  });
  await expect(signalled).resolves.toBeUndefined();

  const ended = client.end("s1");
  expect(answer({})).toMatchObject({
    method: "end",
    params: { session: "s1" },
  });
  await expect(ended).resolves.toBeUndefined();

  const removed = client.remove("s1");
  expect(answer({})).toMatchObject({
    method: "remove",
    params: { session: "s1" },
  });
  await expect(removed).resolves.toBeUndefined();

  const sub = client.subscribe({ after: 3, incarnation: "inc-1" });
  expect(answer({ oldest: 1, latest: 5, gap: false })).toMatchObject({
    method: "subscribe",
    params: { after: 3, incarnation: "inc-1" },
  });
  await expect(sub).resolves.toEqual({ oldest: 1, latest: 5, gap: false });
});

test("AbortSignal cancels pending wait and send requests and cleans up listeners", async () => {
  const [fake, client] = await open();

  const inFlight = new AbortController();
  const waiting = client.wait(
    "s1",
    { exited: true },
    {
      after: { offset: 1, marker: 0 },
      timeout_ms: 5000,
      signal: inFlight.signal,
    }
  );
  const waitReq = fake.requests().at(-1)!;
  expect(waitReq).toMatchObject({
    method: "wait",
    params: {
      session: "s1",
      until: { exited: true },
      after: { offset: 1, marker: 0 },
      timeout_ms: 5000,
    },
  });
  inFlight.abort();
  const cancelReq = fake.requests().at(-1)!;
  expect(cancelReq).toEqual({
    id: waitReq.id + 1,
    method: "cancel",
    params: { id: waitReq.id },
  });
  fake.push(FrameType.Error, 0, {
    id: waitReq.id,
    code: "cancelled",
    message: "cancelled",
  });
  fake.push(FrameType.Reply, 0, {
    id: cancelReq.id,
    result: { cancelled: true },
  });
  await expect(waiting).rejects.toMatchObject({
    kind: "server",
    code: "cancelled",
  });

  const already = new AbortController();
  already.abort();
  const sending = client.send(
    "s1",
    { text: "hi", wait: { until: { exited: true } } },
    { signal: already.signal }
  );
  const [sendReq, sendCancel] = fake.requests().slice(-2);
  expect(sendReq!.method).toBe("send");
  expect(sendCancel).toEqual({
    id: sendReq!.id + 1,
    method: "cancel",
    params: { id: sendReq!.id },
  });
  fake.push(FrameType.Error, 0, {
    id: sendReq!.id,
    code: "cancelled",
    message: "cancelled",
  });
  fake.push(FrameType.Reply, 0, {
    id: sendCancel!.id,
    result: { cancelled: true },
  });
  await expect(sending).rejects.toMatchObject({
    kind: "server",
    code: "cancelled",
  });

  const unused = new AbortController();
  const settled = client.wait(
    "s1",
    { exited: true },
    { signal: unused.signal }
  );
  const settledReq = fake.requests().at(-1)!;
  fake.push(FrameType.Reply, 0, {
    id: settledReq.id,
    result: { reason: "exited", at: { offset: 0, marker: 0 } },
  });
  await expect(settled).resolves.toMatchObject({ reason: "exited" });
  const beforeAbort = fake.requests().length;
  unused.abort();
  expect(fake.requests().length).toBe(beforeAbort);
});

test("onEvent and onEnd dispatch to multiple listeners, unsubscribe, and close rejects immediately", async () => {
  const [fake, client] = await open();
  fake.closeSynchronously = false;

  const first: Event[] = [];
  const second: Event[] = [];
  const stopFirst = client.onEvent((e) => {
    first.push(e);
  });
  client.onEvent((e) => {
    second.push(e);
  });

  const e1: Event = { seq: 1, event: "bell", id: "s1" };
  const e2: Event = { seq: 2, event: "session_removed", id: "s1" };
  fake.push(FrameType.Event, 0, e1);
  stopFirst();
  fake.push(FrameType.Event, 0, e2);
  expect(first).toEqual([e1]);
  expect(second).toEqual([e1, e2]);

  const ended: ClientError[] = [];
  client.onEnd((err) => {
    ended.push(err);
  });
  const pending = client.list();
  client.close();
  expect(fake.closed).toBe(true);
  await expect(pending).rejects.toMatchObject({ kind: "closed" });
  await expect(client.list()).rejects.toMatchObject({ kind: "closed" });
  expect(ended).toHaveLength(1);
  expect(ended[0]!.kind).toBe("closed");

  const late: ClientError[] = [];
  client.onEnd((err) => {
    late.push(err);
  });
  expect(late).toEqual(ended);

  fake.onClose?.();
  expect(ended).toHaveLength(1);
});

test("UnixSocketTransport frames fragmented chunks, buffers early frames, and handles framing errors", async () => {
  const socket = new FakeByteSocket();
  const transport = new UnixSocketTransport(socket, 1024);

  const f1 = encodeFrame(
    FrameType.Welcome,
    0,
    new TextEncoder().encode('{"ok":1}')
  );
  const f2 = encodeFrame(
    FrameType.Event,
    0,
    new TextEncoder().encode('{"ok":2}')
  );
  const combined = new Uint8Array(f1.length + f2.length);
  combined.set(f1, 0);
  combined.set(f2, f1.length);

  socket.emit("data", combined.subarray(0, 5));
  socket.emit("data", combined.subarray(5, f1.length + 3));
  socket.emit("data", combined.subarray(f1.length + 3));

  const received: Uint8Array[] = [];
  transport.onMessage = (bytes) => {
    received.push(bytes);
  };
  expect(received).toEqual([f1, f2]);

  const bad = new Uint8Array(10);
  bad[0] = 0xff;
  socket.emit("data", bad);
  expect(socket.destroyed).toBe(true);
  expect(received.at(-1)).toEqual(new Uint8Array(0));

  let closedNotified = false;
  transport.onClose = () => {
    closedNotified = true;
  };
  await new Promise<void>((resolve) => {
    queueMicrotask(resolve);
  });
  expect(closedNotified).toBe(true);
});

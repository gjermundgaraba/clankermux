import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { beforeAll, expect, test } from "vitest";

import access from "../../../../../spec/V2/access.json";
import finality from "../../../../../spec/V2/finality.json";
import type { Action } from "../../src/client/attachment.ts";
import { Attachment } from "../../src/client/attachment.ts";
import { ClientError } from "../../src/client/connection.ts";
import { Engine, readyEnd } from "../../src/engine/index.ts";
import { FrameType } from "../../src/proto/index.ts";
import type { Attached, ErrorMessage, Frame } from "../../src/proto/index.ts";
import { output, session, welcome } from "./bodies.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
let engine: Engine;
beforeAll(async () => {
  engine = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
});

function frame(type: FrameType, payload: Uint8Array): Frame {
  return { header: { type, channel: 1, length: payload.length }, payload };
}

function json(type: FrameType, body: unknown): Frame {
  return frame(type, new TextEncoder().encode(JSON.stringify(body)));
}

const outputFrame = (offset: number, text: string) =>
  frame(FrameType.Output, output(offset, text));

function attached(
  offset: number,
  marker: number,
  bytes: Uint8Array,
  id = "s"
): Frame {
  const body: Attached = {
    offset,
    marker,
    cols: 10,
    rows: 3,
    session: session(id),
    snapshot_bytes: bytes.length,
  };
  return json(FrameType.Attached, body);
}

function snapshotOf(text: string): Uint8Array {
  const source = engine.terminalNew(10, 3);
  source.write(new TextEncoder().encode(text));
  const bytes = source.snapshot();
  source.free();
  return bytes;
}

test("bootstraps, holds after a resize, and resumes", () => {
  const bytes = snapshotOf("one\r\ntwo\r\n");
  const ready = readyEnd(bytes)!;
  const a = new Attachment(engine);
  a.open(welcome("inc"));
  expect(a.handle(attached(100, 2, bytes))).toEqual([]);
  expect(
    a.handle(frame(FrameType.Snapshot, bytes.subarray(0, ready - 1)))
  ).toEqual([]);
  expect(
    a.handle(frame(FrameType.Snapshot, bytes.subarray(ready - 1, ready)))
  ).toEqual([{ type: "screen" }]);
  expect(a.handle(frame(FrameType.SnapshotReady, new Uint8Array()))).toEqual(
    []
  );
  expect(a.term()!.formatPlain().trimEnd()).toBe("one\ntwo");
  expect(a.handle(outputFrame(100, "x"))).toEqual([
    { type: "output", bytes: new TextEncoder().encode("x") },
  ]);
  expect(
    a.handle(
      json(FrameType.Resized, { seq: 3, offset: 101, cols: 20, rows: 5 })
    )
  ).toEqual([]);
  expect(a.handle(outputFrame(101, "y"))).toEqual([]);
  expect(a.handle(frame(FrameType.Snapshot, bytes.subarray(ready)))).toEqual(
    []
  );
  expect(a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()))).toEqual([
    { type: "resized", cols: 20, rows: 5 },
    { type: "output", bytes: new TextEncoder().encode("y") },
  ]);
  expect(a.term()!.formatPlain().trimEnd()).toBe("one\ntwo\nxy");
  expect(a.term()!.cols).toBe(20);
  expect(a.resume()).toEqual({ incarnation: "inc", offset: 102, marker: 3 });
  const resumed: Attached = {
    offset: 102,
    marker: 3,
    cols: 20,
    rows: 5,
    session: session("s"),
  };
  expect(a.handle(json(FrameType.Attached, resumed))).toEqual([
    { type: "resumed" },
  ]);
  expect(() => a.handle(outputFrame(5, "z"))).toThrow(
    expect.objectContaining({
      kind: "desync",
      message: expect.stringMatching(/OUTPUT at 5/u) as unknown,
    })
  );
  expect(() =>
    a.handle(json(FrameType.Resized, { seq: 9, offset: 102, cols: 1, rows: 1 }))
  ).toThrow(expect.objectContaining({ kind: "desync" }));
  expect(
    a.handle(json(FrameType.Exited, { seq: 4, offset: 102, exit: { code: 0 } }))
  ).toEqual([{ type: "exited", exit: { code: 0 } }]);
  expect(a.ended()).toBe(true);
  expect(a.closed()).toBe(false);
  expect(a.resume()).toBeUndefined();
  expect(a.term()!.formatPlain().trimEnd()).toBe("one\ntwo\nxy");
  expect(() => a.handle(outputFrame(102, "late"))).toThrow(
    /outside the stream/u
  );
  expect(a.term()!.formatPlain().trimEnd()).toBe("one\ntwo\nxy");
  a.free();
});

test("a resume needs a terminal", () => {
  const a = new Attachment(engine);
  a.open(welcome("inc"));
  const resumed: Attached = {
    offset: 0,
    marker: 0,
    cols: 10,
    rows: 3,
    session: session("s"),
  };
  expect(() => a.handle(json(FrameType.Attached, resumed))).toThrow(
    /resume without a terminal/u
  );
  a.free();
});

test("an EXITED during a bootstrap waits for SNAPSHOT_END", () => {
  const bytes = snapshotOf("one\r\ntwo\r\n");
  const ready = readyEnd(bytes)!;
  const a = new Attachment(engine);
  a.open(welcome("inc"));
  a.handle(attached(100, 0, bytes));
  expect(a.handle(frame(FrameType.Snapshot, bytes.subarray(0, ready)))).toEqual(
    [{ type: "screen" }]
  );
  a.handle(frame(FrameType.SnapshotReady, new Uint8Array()));
  expect(
    a.handle(json(FrameType.Exited, { seq: 1, offset: 100, exit: { code: 3 } }))
  ).toEqual([]);
  expect(a.ended()).toBe(false);
  a.handle(frame(FrameType.Snapshot, bytes.subarray(ready)));
  expect(a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()))).toEqual([
    { type: "exited", exit: { code: 3 } },
  ]);
  expect(a.ended()).toBe(true);
  expect(() =>
    a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()))
  ).toThrow(/outside a bootstrap/u);
  expect(a.ended()).toBe(true);
  a.free();
});

test("a snapshot cut before FINISH is a protocol error", () => {
  const bytes = snapshotOf("one\r\ntwo\r\n");
  const ready = readyEnd(bytes)!;
  const a = new Attachment(engine);
  a.open(welcome("inc"));
  a.handle(attached(0, 0, bytes));
  a.handle(frame(FrameType.Snapshot, bytes.subarray(0, ready)));
  a.handle(frame(FrameType.SnapshotReady, new Uint8Array()));
  a.handle(frame(FrameType.Snapshot, bytes.subarray(ready, -1)));
  expect(() =>
    a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()))
  ).toThrow(
    expect.objectContaining({
      kind: "protocol",
      message: expect.stringMatching(/FINISH/u) as unknown,
    })
  );
  a.free();
});

test("the cursor keeps the incarnation it was obtained under", () => {
  const bytes = snapshotOf("");
  const a = new Attachment(engine);
  const bootstrap = () => {
    a.handle(attached(7, 0, bytes));
    a.handle(frame(FrameType.Snapshot, bytes));
    a.handle(frame(FrameType.SnapshotReady, new Uint8Array()));
    a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()));
  };
  a.open(welcome("first"));
  bootstrap();
  expect(a.resume()!.incarnation).toBe("first");
  expect(a.open(welcome("second"))!.incarnation).toBe("first");
  bootstrap();
  expect(a.resume()!.incarnation).toBe("second");
  a.free();
});

test("a gap discards and errors classify", () => {
  const a = new Attachment(engine);
  expect(a.handle(json(FrameType.Gap, { from: 1, to: 9 }))).toEqual([
    { type: "gap" },
  ]);
  expect(a.ended()).toBe(false);
  expect(() =>
    a.handle(frame(FrameType.Gap, new TextEncoder().encode("{")))
  ).toThrow(/malformed/u);
  const soft: ErrorMessage = { code: "read_only", message: "" };
  expect(a.handle(json(FrameType.Error, soft))).toEqual([
    { type: "error", error: soft },
  ]);
  expect(a.ended()).toBe(false);
  const hard: ErrorMessage = { code: "too_slow", message: "" };
  a.handle(json(FrameType.Error, hard));
  expect(a.ended()).toBe(true);
  expect(a.closed()).toBe(true);
  expect(() => a.handle(json(FrameType.Welcome, {}))).toThrow(
    /on an attachment/u
  );
});

test("held bootstrap overflow ends without a resume and allows a fresh open", () => {
  const bytes = snapshotOf("before");
  const ready = readyEnd(bytes)!;
  const a = new Attachment(engine);
  a.open(welcome("inc"));
  a.handle(attached(100, 0, bytes));
  a.handle(frame(FrameType.Snapshot, bytes.subarray(0, ready)));
  a.handle(json(FrameType.Resized, { seq: 1, offset: 100, cols: 20, rows: 5 }));
  const chunk = "x".repeat(64 * 1024);
  for (let i = 0; i < 63; i++) {
    expect(a.handle(outputFrame(100 + i * chunk.length, chunk))).toEqual([]);
  }
  expect(() => a.handle(outputFrame(100 + 63 * chunk.length, chunk))).toThrow(
    expect.objectContaining({ kind: "desync" })
  );
  expect(a.ended()).toBe(true);
  expect(a.closed()).toBe(false);
  expect(a.resume()).toBeUndefined();
  expect(a.term()!.cols).toBe(10);
  expect(a.term()!.formatPlain().trimEnd()).toBe("before");
  a.open(welcome("inc"));
  a.handle(attached(200, 1, bytes));
  a.handle(frame(FrameType.Snapshot, bytes));
  a.handle(frame(FrameType.SnapshotEnd, new Uint8Array()));
  expect(a.resume()!.offset).toBe(200);
  a.free();
});

interface Observation {
  offset?: number;
  seq?: number;
  kind: string;
  text?: string;
  cols?: number;
  rows?: number;
  code?: number;
}

function openViewer(channel: number, bootstrap: boolean, id: string) {
  const bytes = snapshotOf("");
  const ready = readyEnd(bytes)!;
  const a = new Attachment(engine);
  const send = (message: Frame) => {
    message.header.channel = channel;
    return a.handle(message);
  };
  a.open(welcome("inc"));
  send(attached(0, 0, bytes, id));
  send(frame(FrameType.Snapshot, bytes.subarray(0, ready)));
  send(frame(FrameType.SnapshotReady, new Uint8Array()));
  const tail = bytes.subarray(ready);
  if (!bootstrap) {
    send(frame(FrameType.Snapshot, tail));
    send(frame(FrameType.SnapshotEnd, new Uint8Array()));
  }
  return {
    a,
    send,
    tail,
    bootstrap,
    text: "",
    cols: 10,
    rows: 3,
    pending: [] as Action[],
  };
}

test("CLOSED detached ends a streaming attachment and clears its resume", () => {
  const { a, send } = openViewer(1, false, "s");
  try {
    expect(a.resume()).toBeDefined();
    expect(send(json(FrameType.Closed, { reason: "detached" }))).toEqual([
      { type: "closed", reason: "detached" },
    ]);
    expect(a.ended()).toBe(true);
    expect(a.closed()).toBe(true);
    expect(a.resume()).toBeUndefined();
  } finally {
    a.free();
  }
});

test.each(access.errors)("a streaming attachment handles ERROR %s", (code) => {
  const { a, send } = openViewer(1, false, "s");
  try {
    const error = { code, message: "" };
    expect(send(json(FrameType.Error, error))).toEqual([
      { type: "error", error },
    ]);
    const keep = access.keepsAttachment.includes(code);
    expect(a.closed()).toBe(!keep);
    expect(a.resume() !== undefined).toBe(keep);
  } finally {
    a.free();
  }
});

function receive(
  view: ReturnType<typeof openViewer>,
  step: Observation,
  bad: boolean
) {
  const { a } = view;
  const expected: Action[] = [];
  let message: Frame;
  switch (step.kind) {
    case "output": {
      const text = step.text!;
      message = outputFrame(step.offset!, text);
      if (!bad) {
        view.text += text;
        expected.push({
          type: "output",
          bytes: new TextEncoder().encode(text),
        });
      }
      break;
    }
    case "resized": {
      const cols = step.cols!;
      const rows = step.rows!;
      message = json(FrameType.Resized, {
        offset: step.offset!,
        seq: step.seq!,
        cols,
        rows,
      });
      if (!bad) {
        view.cols = cols;
        view.rows = rows;
        expected.push({ type: "resized", cols, rows });
      }
      break;
    }
    case "exited": {
      const exit = { code: step.code! };
      message = json(FrameType.Exited, {
        offset: step.offset!,
        seq: step.seq!,
        exit,
      });
      if (!bad) {
        (view.bootstrap ? view.pending : expected).push({
          type: "exited",
          exit,
        });
      }
      break;
    }
    case "snapshot": {
      message = frame(FrameType.Snapshot, view.tail);
      break;
    }
    case "snapshot_end": {
      message = frame(FrameType.SnapshotEnd, new Uint8Array());
      view.bootstrap = false;
      expected.push(...view.pending);
      break;
    }
    case "closed": {
      message = json(FrameType.Closed, { reason: "closed" });
      expected.push({ type: "closed", reason: "closed" });
      break;
    }
    default: {
      throw new Error(step.kind);
    }
  }
  let actions: Action[] | undefined;
  try {
    actions = view.send(message);
  } catch (error) {
    if (!bad || !(error instanceof ClientError) || error.kind !== "protocol") {
      throw error;
    }
  }
  if (actions) {
    expect(actions).toEqual(expected);
  }
  const last = expected.at(-1)?.type;
  expect(a.ended()).toBe(
    !view.bootstrap && (bad || last === "exited" || last === "closed")
  );
  expect(a.term()!.formatPlain().trimEnd()).toBe(view.text);
  expect([a.term()!.cols, a.term()!.rows]).toEqual([view.cols, view.rows]);
}

test.each(finality.examples)(
  "stream finality: $name",
  ({ batches, firstBad }) => {
    const viewers = new Map<string, ReturnType<typeof openViewer>>();
    try {
      for (const [index, step] of batches.flat().entries()) {
        const key = `${step.connection}:${step.channel}`;
        if (step.kind === "open") {
          viewers.get(key)?.a.free();
          viewers.set(
            key,
            openViewer(
              step.channel,
              "mode" in step && step.mode === "bootstrap",
              String(index)
            )
          );
        } else {
          receive(
            viewers.get(key)!,
            step,
            firstBad === index ||
              (step.kind === "snapshot_end" &&
                firstBad !== null &&
                index > firstBad)
          );
        }
      }
    } finally {
      for (const { a } of viewers.values()) {
        a.free();
      }
    }
  }
);

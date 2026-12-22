import { strict as assert } from "node:assert";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { Attachment } from "../../../web/packages/clankermux/src/client/attachment.ts";
import { ClientError } from "../../../web/packages/clankermux/src/client/connection.ts";
import { Engine, readyEnd } from "../../../web/packages/clankermux/src/engine/index.ts";
import { FrameType } from "../../../web/packages/clankermux/src/proto/index.ts";

const engine = await Engine.load(
  readFileSync(new URL("../../../web/packages/clankermux/ghostty-vt.wasm", import.meta.url)),
);
const seed = engine.terminalNew(10, 3);
const bytes = seed.snapshot();
seed.free();
const data = execFileSync(
  "lean",
  ["-DwarningAsError=true", "--run", fileURLToPath(new URL("WebAttachmentVectors.lean", import.meta.url))],
  { input: bytes.join(" "), encoding: "utf8" },
);
const [timing, budget, ...cases] = data.trim().split("\n").map((row) => JSON.parse(row));
const traces = cases.slice(4);
assert.equal(traces.length, 600);
assert.equal(readyEnd(bytes), timing.ready);
assert.deepEqual(timing.requested, [false, true]);
assert.deepEqual(timing.observed, [true, false]);

const frame = (type, payload = new Uint8Array()) => ({
  header: { type, channel: 1, length: payload.length },
  payload,
});
const json = (type, body) => frame(type, new TextEncoder().encode(JSON.stringify(body)));
const welcome = (incarnation) => ({ incarnation, limits: { continuation: 1 << 20 } });
const snapshot = (part) => frame(FrameType.Snapshot, part);
const screen = (shown) => shown ? [{ type: "screen" }] : [];

function packet(input) {
  if (input === null) return frame(FrameType.SnapshotEnd);
  const [type, body] = input;
  if (type !== "Output") return json(FrameType[type], body);
  const [offset, text] = body;
  const raw = new Uint8Array(8 + text.length);
  new DataView(raw.buffer).setBigUint64(0, BigInt(offset), true);
  raw.set(text, 8);
  return frame(FrameType.Output, raw);
}

function action([type, body]) {
  switch (type) {
    case "Output": return { type: "output", bytes: Uint8Array.from(body[1]) };
    case "Resized": return { type: "resized", cols: body.cols, rows: body.rows };
    case "Exited": return { type: "exited", exit: body.exit };
    default: throw new Error(type);
  }
}

const open = { offset: 100, marker: 2, cols: 10, rows: 3, session: { status: "running" } };

const boundaries = new Set();
let screenTiming;
function readyScreen(a, chunk, boundary) {
  const actions = [a.handle(snapshot(chunk)), a.handle(frame(FrameType.SnapshotReady))];
  const mode = actions[0].length ? "observed" : "requested";
  assert.deepEqual(actions, timing[mode].map(screen), boundary + ": expected exactly one screen action");
  screenTiming ??= mode;
  assert.equal(mode, screenTiming, "inconsistent screen timing");
  boundaries.add(boundary);
}

function boot(a, session = open.session) {
  assert.equal(a.open(welcome("first")), undefined);
  assert.deepEqual(a.handle(json(FrameType.Attached, { ...open, session, snapshot_bytes: bytes.length })), []);
  const { ready } = timing;
  assert.deepEqual(a.handle(snapshot(bytes.subarray(0, ready - 1))), screen(timing.before));
  assert.ok(a.term() === undefined);
  readyScreen(a, bytes.subarray(ready - 1, ready), "split");
  const term = a.term();
  assert.ok(term);
  return term;
}

function check(trace) {
  const a = new Attachment(engine);
  try {
    const term = boot(a);
    let text = "";
    let cols = 10;
    let rows = 3;
    for (const step of trace) {
      if (step.input === null) assert.deepEqual(a.handle(snapshot(bytes.subarray(timing.ready))), []);
      const raw = packet(step.input);
      const effects = step.effects.map(action);
      if (step.error) {
        assert.throws(() => a.handle(raw), (e) => e instanceof ClientError && e.kind === step.error);
      } else {
        assert.deepEqual(a.handle(raw), effects);
      }
      for (const effect of effects) {
        if (effect.type === "output") text += new TextDecoder().decode(effect.bytes);
        if (effect.type === "resized") ({ cols, rows } = effect);
      }
      assert.ok(a.term() === term);
      assert.equal(term.formatPlain().trimEnd(), text);
      assert.deepEqual([term.cols, term.rows], [cols, rows]);
      assert.equal(a.ended(), step.ended);
      assert.equal(a.closed(), false);
      assert.deepEqual(a.resume(), step.resume ?? undefined);
    }
    const { resume, error } = trace.at(-1);
    if (error || !resume) return;
    assert.deepEqual(a.open(welcome("first")), resume);
    const reply = { ...open, cols, rows, offset: resume.offset, marker: resume.marker };
    assert.deepEqual(a.handle(json(FrameType.Attached, reply)), [{ type: "resumed" }]);
    assert.ok(a.term() === term);
    assert.deepEqual(a.open(welcome("other")), resume);
    assert.deepEqual(a.handle(json(FrameType.Attached, { ...open, snapshot_bytes: bytes.length })), []);
    assert.ok(a.term() === undefined);
    readyScreen(a, bytes, "reopen");
    assert.deepEqual(a.handle(frame(FrameType.SnapshotEnd)), []);
    assert.deepEqual(a.resume(), { incarnation: "other", offset: open.offset, marker: open.marker });
    assert.deepEqual(a.handle(json(FrameType.Gap, { from: 100, to: 200 })), [{ type: "gap" }]);
    assert.ok(a.term() === undefined);
    assert.equal(a.resume(), undefined);
  } finally {
    a.free();
  }
}
for (const trace of traces) check(trace);

for (const [last, overflow] of budget.final) {
  const a = new Attachment(engine);
  try {
    const term = boot(a);
    assert.deepEqual(a.handle(packet(budget.resize)), []);
    let offset = open.offset;
    for (const size of [...budget.sizes, last]) {
      const input = packet(["Output", [offset, new Uint8Array(size - 8)]]);
      if (overflow && size === last) {
        assert.throws(() => a.handle(input), (e) => e instanceof ClientError && e.kind === "desync");
      } else {
        assert.deepEqual(a.handle(input), []);
      }
      offset += size - 8;
    }
    assert.equal(a.ended(), overflow);
    assert.ok(a.term() === term);
    assert.equal(term.cols, open.cols);
    assert.equal(a.resume(), undefined);
  } finally {
    a.free();
  }
}

for (const { exited, complete, reject, ended } of cases.slice(0, 4)) {
  const a = new Attachment(engine);
  try {
    const term = boot(a, exited ? { status: "exited", exit: { code: 7 } } : open.session);
    assert.deepEqual(a.handle(snapshot(bytes.subarray(timing.ready, complete ? bytes.length : -1))), []);
    const end = frame(FrameType.SnapshotEnd);
    if (reject) {
      assert.throws(() => a.handle(end), (e) => e instanceof ClientError && e.kind === "protocol");
    } else {
      assert.deepEqual(a.handle(end), []);
    }
    assert.equal(a.ended(), ended);
    assert.equal(a.closed(), false);
    assert.ok(a.term() === term);
    assert.equal(a.resume() === undefined, ended || reject);
  } finally {
    a.free();
  }
}
console.log("Web attachment: 600 distinct traces, three queue boundaries and four FINISH cases");
assert.deepEqual(boundaries, new Set(["split", "reopen"]));
assert.equal(screenTiming, "observed", "Screen timing now matches SNAPSHOT_READY; update the documented counterexample");

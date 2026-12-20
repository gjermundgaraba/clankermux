import { expect, expectTypeOf, test } from "vitest";

import vectors from "../../../../../crates/proto/vectors/frames.json";
import limits from "../../../../../crates/proto/vectors/limits.json";
import access from "../../../../../spec/V2/access.json";
import frameRules from "../../../../../spec/V2/frames.json";
import header from "../../../../../spec/V2/header.json";
import {
  ACKABLE_ATTENTION_STATES,
  FrameError,
  FrameType,
  HEADER_LEN,
  KEEPS_ATTACHMENT,
  StreamFramer,
  VERSION,
  encodeFrame,
  parseFrame,
  parseOutput,
} from "../../src/proto/index.ts";
import type {
  CursorParams,
  Method,
  Methods,
  Resume,
  Session,
} from "../../src/proto/index.ts";
import { vectors as messages } from "./messages.ts";

type WaitCursor = (typeof messages)["params/wait"]["after"];
expectTypeOf<CursorParams>().toExtend<WaitCursor>();
expectTypeOf<Pick<Session, keyof WaitCursor>>().toExtend<WaitCursor>();
expectTypeOf<Resume>().toExtend<(typeof messages)["open/full"]["resume"]>();

expectTypeOf<Method>().toEqualTypeOf<keyof Methods>();
expectTypeOf<FrameType>().toEqualTypeOf<
  (typeof FrameType)[keyof typeof FrameType]
>();
expectTypeOf<number>().not.toExtend<FrameType>();

test("protocol constants match the Lean exports", () => {
  expect(VERSION).toBe(header.protocol);
  expect(HEADER_LEN).toBe(header.length);
  expect(KEEPS_ATTACHMENT.toSorted()).toEqual(
    access.keepsAttachment.toSorted()
  );
  expect(ACKABLE_ATTENTION_STATES).toEqual(new Set(access.ackable));
});

function hex(s: string): Uint8Array {
  return Uint8Array.from(Buffer.from(s, "hex"));
}

function snake(name: string): string {
  return name.replaceAll(
    /[A-Z]/gu,
    (c, i) => (i === 0 ? "" : "_") + c.toLowerCase()
  );
}

test("frame types match the vector table", () => {
  const table = Object.fromEntries(
    Object.entries(FrameType).map(([name, value]) => [snake(name), value])
  );
  expect(table).toEqual(vectors.types);
  const expected = frameRules.map(({ name, type }) => {
    const key = name
      .split("_")
      .map((word) => word[0]! + word.slice(1).toLowerCase())
      .join("");
    return [key, type];
  });
  expect(Object.keys(FrameType)).toHaveLength(expected.length);
  expect(FrameType).toStrictEqual(Object.fromEntries(expected));
});

test("frame vectors", () => {
  for (const v of vectors.frames) {
    if ("error" in v) {
      let error: unknown;
      try {
        parseFrame(hex(v.hex), limits.max_frame);
      } catch (error_) {
        error = error_;
      }
      expect(error, v.name).toBeInstanceOf(FrameError);
      expect((error as FrameError).kind, v.name).toBe(v.error);
      continue;
    }
    const frame = parseFrame(hex(v.hex), limits.max_frame);
    expect(frame.header, v.name).toEqual({
      type: v.type,
      channel: v.channel,
      length: v.payload.length / 2,
    });
    expect(Buffer.from(frame.payload).toString("hex"), v.name).toBe(v.payload);
    const expected = hex(v.hex);
    expected[1] = 0;
    expect(
      encodeFrame(frame.header.type, v.channel, frame.payload),
      `${v.name}: re-encode`
    ).toEqual(expected);
  }
});

test("OUTPUT needs an eight-byte offset in the safe integer range", () => {
  const output = parseOutput(hex("2a00000000000000616263"))!;
  expect(output.offset).toBe(42);
  expect(new TextDecoder().decode(output.bytes)).toBe("abc");
  expect(parseOutput(hex("0000000001000000"))!.offset).toBe(2 ** 32);
  expect(parseOutput(hex("2a0000000200000041"))).toEqual({
    offset: 2 ** 33 + 42,
    bytes: hex("41"),
  });
  expect(parseOutput(hex("ffffffffffff1f00"))).toEqual({
    offset: Number.MAX_SAFE_INTEGER,
    bytes: new Uint8Array(),
  });
  expect(parseOutput(hex("0000000000002000"))).toBeUndefined();
  expect(parseOutput(hex("2a000000000000"))).toBeUndefined();
});

test("the welcome example advertises the default limits", () => {
  expect(messages["welcome/basic"].limits).toEqual(limits);
});

test("a stream cut at a header's or a frame's edge splits into the same frames", () => {
  const a = encodeFrame(FrameType.Input, 1, new TextEncoder().encode("abc"));
  const b = encodeFrame(FrameType.Close, 1, new Uint8Array());
  const all = new Uint8Array([...a, ...b]);
  for (const cut of [HEADER_LEN - 1, HEADER_LEN, a.length]) {
    const framer = new StreamFramer(1 << 20);
    const frames = [
      ...framer.feed(all.subarray(0, cut)),
      ...framer.feed(all.subarray(cut)),
    ];
    expect(frames.map((f) => [...f])).toEqual([[...a], [...b]]);
  }
  expect(() => new StreamFramer(2).feed(a)).toThrow(FrameError);
});

import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { beforeAll, expect, test, vi } from "vitest";

import { readyEnd, stepEnd } from "../../src/engine/decoder.ts";
import {
  Decoder,
  ENGINE,
  Engine,
  KeyEncoder,
  MouseEncoder,
  RenderState,
  SelectionGesture,
  keyName,
} from "../../src/engine/index.ts";
import type { KeyInput } from "../../src/engine/index.ts";
import { FLAG, NO_COLOR } from "../../src/engine/render.ts";
import { alternateEngine, wasmWithEngine } from "../client/bodies.ts";

const here = fileURLToPath(new URL(".", import.meta.url));
let engine: Engine;
beforeAll(async () => {
  engine = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
});

const utf8 = (s: string) => new TextEncoder().encode(s);
const text = (bytes: Uint8Array) => new TextDecoder().decode(bytes);

test("engine reports the ghostty-vt version embedded in the loaded wasm", async () => {
  expect(engine.id).toBe(ENGINE);
  const alt = alternateEngine();
  const patched = await Engine.load(
    wasmWithEngine(readFileSync(`${here}../../ghostty-vt.wasm`), alt)
  );
  expect(patched.id).toBe(alt);
});

test("memory views are reused and refreshed after an allocation forces wasm growth", async () => {
  const e = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
  const term = e.terminalNew(6, 2);
  term.write(utf8("\x1B[1;31mhi 漢"));
  const before = new RenderState(e);
  const expected = before.update(term);
  const { memory } = e;
  const { view } = e;
  expect(e.memory).toBe(memory);
  expect(e.view).toBe(view);
  e.scratch(memory.byteLength + 65_536, (ptr) => {
    expect(e.memory.buffer).not.toBe(memory.buffer);
    expect(e.view === view).toBe(false);
    expect(e.view.buffer).toBe(e.memory.buffer);
    e.view.setUint32(ptr, 0x12_34_56_78, true);
    expect([...e.memory.subarray(ptr, ptr + 4)]).toEqual([
      0x78, 0x56, 0x34, 0x12,
    ]);
    const grownMemory = e.memory;
    const grownView = e.view;
    expect(e.memory).toBe(grownMemory);
    expect(e.view).toBe(grownView);
  });
  const after = new RenderState(e);
  expect(after.update(term)).toEqual(expected);
  after.free();
  before.free();
  term.free();
});

test("the decoder steps through a snapshot as its bytes arrive", () => {
  const bytes = readFileSync(`${here}fixtures/history.ghostsnp`);
  const decoder = new Decoder(engine, bytes.length);
  decoder.setMaxContinuationBytes(1 << 20);
  const ready = readyEnd(bytes)!;
  decoder.push(bytes.subarray(0, ready - 1));
  expect(decoder.ready()).toBeUndefined();
  expect(() => {
    decoder.drainPages();
  }).toThrow("before READY");
  decoder.push(bytes.subarray(ready - 1, ready));
  const term = decoder.ready()!;
  expect([term.cols, term.rows]).toEqual([20, 5]);
  const before = term.scrollbackRows;
  decoder.drainPages();
  expect(term.scrollbackRows).toBe(before);
  const page = stepEnd(bytes, ready)!;
  decoder.push(bytes.subarray(ready, page));
  decoder.drainPages();
  expect(term.scrollbackRows).toBe(before);
  const nextHeader = page + 10;
  decoder.push(bytes.subarray(page, nextHeader));
  decoder.drainPages();
  expect(term.scrollbackRows).toBeGreaterThan(before);
  decoder.push(bytes.subarray(nextHeader));
  decoder.drainPages();
  expect(decoder.finished()).toBe(true);
  decoder.drainPages();
  const released = decoder.release()!;
  expect(released.formatPlain()).toBe(
    readFileSync(`${here}fixtures/history.txt`, "utf-8")
  );
  released.free();
});

test("streaming decoders keep separate positions across wasm growth", () => {
  const history = readFileSync(`${here}fixtures/history.ghostsnp`);
  const split = readyEnd(history)!;
  const first = new Decoder(engine, history.length);
  first.push(history.subarray(0, split));
  const screen = first.ready()!;
  const rows = screen.scrollbackRows;

  const basic = readFileSync(`${here}fixtures/basic.ghostsnp`);
  const second = new Decoder(engine, basic.length);
  second.push(basic);
  expect(second.ready()!.title).toBe("fixture");
  engine.scratch(engine.memory.byteLength + 65_536, () => {
    first.push(history.subarray(split));
    first.drainPages();
  });
  expect(screen.scrollbackRows).toBeGreaterThan(rows);
  first.free();

  second.drainPages();
  expect(second.finished()).toBe(true);
  expect(second.terminal()!.formatPlain()).toBe(
    readFileSync(`${here}fixtures/basic.txt`, "utf-8")
  );
  second.free();
});

test.each([
  ["ghostty_render_state_row_cells_new", 1, RenderState],
  ["ghostty_mouse_encoder_set", 1, MouseEncoder],
  ["ghostty_selection_gesture_event_new", 3, SelectionGesture],
  ["ghostty_selection_gesture_event_set", 2, SelectionGesture],
] as const)(
  "failed %s releases earlier handles",
  async (fail, occurrence, Owner) => {
    const e = await Engine.load(readFileSync(`${here}../../ghostty-vt.wasm`));
    const live = new Map<number, string>();
    const construct = e.construct.bind(e);
    e.construct = (name, ...args) => {
      const handle = construct(name, ...args);
      live.set(handle, name.replace("_new", "_free"));
      return handle;
    };
    const call = e.call.bind(e);
    let attempts = 0;
    e.call = (name, ...args) => {
      if (name === fail && ++attempts === occurrence) {
        throw new Error("setup failed");
      }
      const handle = args[0]!;
      if (
        name.endsWith("_free") &&
        name !== "ghostty_wasm_free" &&
        handle !== 0
      ) {
        expect(live.get(handle)).toBe(name);
        live.delete(handle);
      }
      return call(name, ...args);
    };
    expect(() => new Owner(e)).toThrow("setup failed");
    expect(live.size).toBe(0);
  }
);

test("a failed streaming decoder constructor releases its input", () => {
  const construct = vi.spyOn(engine, "construct").mockImplementationOnce(() => {
    throw new Error("decoder allocation failed");
  });
  const free = vi.spyOn(engine, "free");
  try {
    expect(() => new Decoder(engine, 1024)).toThrow(
      "decoder allocation failed"
    );
    expect(construct.mock.calls[0]![0]).toBe("ghostty_snapshot_decoder_new");
    expect(free).toHaveBeenCalledWith(expect.any(Number), 1024 + 8);
  } finally {
    construct.mockRestore();
    free.mockRestore();
  }
});

test("wasm allocations above 2 GiB give unsigned byte offsets", () => {
  const call = vi.spyOn(engine, "call").mockReturnValueOnce(-2_147_483_648);
  try {
    expect(engine.alloc(8)).toBe(2_147_483_648);
  } finally {
    call.mockRestore();
  }
});

test("the snapshot and reader header must fit in wasm32", () => {
  expect(() => new Decoder(engine, 0xff_ff_ff_ff)).toThrow(
    "invalid snapshot size"
  );
});

test("the decoder refuses more bytes than declared", () => {
  const decoder = new Decoder(engine, 4);
  expect(() => {
    decoder.push(new Uint8Array(5));
  }).toThrow(/declared/u);
  decoder.free();
});

test("render state reports changed rows, styles, wide cells and the cursor", () => {
  const term = engine.terminalNew(6, 2);
  const state = new RenderState(engine);
  term.write(utf8("\x1B[1;38;2;255;0;0mhi\x1B[0m 漢"));
  let frame = state.update(term);
  expect([frame.cols, frame.rows, frame.full]).toEqual([6, 2, true]);
  expect(frame.lines.map((r) => r.y)).toEqual([0, 1]);
  const row = frame.lines[0]!.cells;
  expect(row.map((c) => c.text)).toEqual(["h", "i", " ", "漢", "", ""]);
  expect(row[0]).toMatchObject({
    fg: 0xff_00_00,
    bg: NO_COLOR,
    flags: FLAG.BOLD,
    underline: 0,
  });
  expect(row[2]).toMatchObject({ fg: NO_COLOR, flags: 0 });
  expect(row[3]!.flags & FLAG.WIDE).toBe(FLAG.WIDE);
  expect(row[4]!.flags & FLAG.SPACER).toBe(FLAG.SPACER);
  expect(frame.cursor).toMatchObject({ x: 5, y: 0, visible: true });
  state.clean();

  term.write(utf8("\r\n\x1B[4mu"));
  frame = state.update(term);
  expect(frame.full).toBe(false);
  expect(frame.lines.map((r) => r.y)).toEqual([0, 1]);
  expect(frame.lines[1]!.cells[0]).toMatchObject({ text: "u", underline: 1 });
  state.clean();
  term.write(utf8("v"));
  frame = state.update(term);
  expect(frame.lines.map((r) => r.y)).toEqual([1]);
  state.clean();
  expect(state.update(term).lines).toEqual([]);
  state.free();
  term.free();
});

test("individual SGR attributes and underline styles survive changes within a row", () => {
  const term = engine.terminalNew(16, 2);
  const state = new RenderState(engine);
  try {
    const attrs = [1, 2, 3, 5, 7, 8, 9, 53, 4, 21, "4:3", "4:4", "4:5"];
    term.write(utf8(attrs.map((attr) => `\x1B[0;${attr}mx`).join("")));
    const { cells } = state.update(term).lines[0]!;
    expect(cells.slice(0, 8).map((c) => c.flags)).toEqual([
      FLAG.BOLD,
      FLAG.FAINT,
      FLAG.ITALIC,
      FLAG.BLINK,
      FLAG.INVERSE,
      FLAG.INVISIBLE,
      FLAG.STRIKETHROUGH,
      FLAG.OVERLINE,
    ]);
    expect(cells.slice(8, 13).map((c) => c.underline)).toEqual([1, 2, 3, 4, 5]);
  } finally {
    state.free();
    term.free();
  }
});

test("key names follow KeyboardEvent.code", () => {
  expect(keyName("KeyA")).toBe("A");
  expect(keyName("Digit0")).toBe("DIGIT_0");
  expect(keyName("ArrowUp")).toBe("ARROW_UP");
  expect(keyName("Numpad5")).toBe("NUMPAD_5");
  expect(keyName("F12")).toBe("F12");
  expect(keyName("IntlBackslash")).toBe("INTL_BACKSLASH");
  expect(keyName("MediaTrackNext")).toBe("MEDIA_TRACK_NEXT");
  for (const code of [
    "KeyA",
    "Digit0",
    "ArrowUp",
    "Backquote",
    "Enter",
    "ShiftLeft",
    "NumpadAdd",
  ]) {
    expect(engine.hasEnumValue("GhosttyKey", keyName(code))).toBe(true);
  }
});

function keyboard() {
  const term = engine.terminalNew(10, 2);
  const keys = new KeyEncoder(engine);
  const press = (
    code: string,
    key: string,
    mods: Partial<KeyInput> = {}
  ): string =>
    text(
      keys.encode(term, {
        code,
        key,
        action: "press",
        shift: false,
        ctrl: false,
        alt: false,
        meta: false,
        ...mods,
      })
    );
  return { term, keys, press };
}

test("key text outlives its event even when encoding fails on retry", () => {
  const { term, keys, press } = keyboard();
  const call = engine.call.bind(engine);
  let borrowed = 0;
  let failRetry = false;
  const calls = vi.spyOn(engine, "call").mockImplementation((name, ...args) => {
    if (name === "ghostty_key_event_set_utf8") {
      borrowed = engine.field("GhosttyString", args[1]!, "ptr");
    } else if (name === "ghostty_key_event_free") {
      borrowed = 0;
    } else if (name === "ghostty_wasm_free") {
      expect(args[0]).not.toBe(borrowed);
    } else if (
      name === "ghostty_key_encoder_encode" &&
      failRetry &&
      args[3]! > 64
    ) {
      throw new Error("failed retry");
    }
    return call(name, ...args);
  });
  try {
    const long = "a".repeat(80);
    expect(press("KeyA", long)).toBe(long);
    failRetry = true;
    expect(() => press("KeyA", long)).toThrow("failed retry");
    expect(press("Enter", "Enter")).toBe("\r");
  } finally {
    calls.mockRestore();
    keys.free();
    term.free();
  }
});

test("keys encode with the terminal's modes", () => {
  const { term, keys, press } = keyboard();
  expect(press("KeyA", "a")).toBe("a");
  expect(press("KeyA", "A", { shift: true })).toBe("A");
  expect(press("KeyC", "c", { ctrl: true })).toBe("\x03");
  expect(press("KeyX", "x", { alt: true })).toBe("\x1Bx");
  expect(
    press("Digit8", "[", { alt: true, altComposed: true, unshifted: "8" })
  ).toBe("[");
  expect(
    press("Digit8", "{", {
      alt: true,
      shift: true,
      altComposed: true,
      unshifted: "8",
    })
  ).toBe("{");
  expect(
    press("Digit2", "@", {
      ctrl: true,
      alt: true,
      altComposed: true,
      unshifted: "2",
    })
  ).toBe("@");
  expect(
    press("KeyB", "∫", { alt: true, altComposed: true, unshifted: "b" })
  ).toBe("∫");
  expect(press("Enter", "Enter")).toBe("\r");
  expect(press("Backspace", "Backspace")).toBe("\x7F");
  expect(press("ArrowUp", "ArrowUp")).toBe("\x1B[A");
  expect(press("ShiftLeft", "Shift")).toBe("");
  expect(press("KeyA", "a", { composing: true })).toBe("");
  term.write(utf8("\x1B[?1h"));
  expect(press("ArrowUp", "ArrowUp")).toBe("\x1BOA");
  term.write(utf8("\x1B[>11u"));
  expect(press("Digit1", "!", { shift: true, unshifted: "1" })).toBe(
    "\x1B[49;2u"
  );
  expect(
    press("Digit1", "!", { shift: true, ctrl: true, unshifted: "1" })
  ).toBe("\x1B[49;6u");
  expect(press("KeyA", "A", { shift: true })).toBe("\x1B[97;2u");
  keys.free();
  term.free();
});

test("under the kitty protocol's disambiguation, text that shift made goes as text", () => {
  const { term, keys, press } = keyboard();
  for (const flags of ["1", "3"]) {
    term.write(utf8(`\x1B[>${flags}u`));
    expect(press("Escape", "Escape")).toBe("\x1B[27u");
    expect(press("KeyC", "c", { ctrl: true, unshifted: "c" })).toBe(
      "\x1B[99;5u"
    );
    expect(press("KeyA", "A", { shift: true, unshifted: "a" })).toBe("A");
    expect(press("Semicolon", ":", { shift: true, unshifted: ";" })).toBe(":");
    expect(press("Period", ":", { shift: true, unshifted: "." })).toBe(":");
    expect(press("Quote", '"', { shift: true, unshifted: "\u00E6" })).toBe('"');
    expect(press("Backslash", "|", { shift: true, unshifted: "@" })).toBe("|");
    expect(press("Equal", "`", { shift: true, unshifted: "\\" })).toBe("`");
    expect(
      press("Digit8", "{", {
        alt: true,
        shift: true,
        altComposed: true,
        unshifted: "8",
      })
    ).toBe("{");
    expect(press("KeyA", "A", { shift: true })).toBe("A");
    expect(press("Digit1", "!", { shift: true })).toBe("!");
    expect(press("Tab", "Tab", { shift: true })).toBe("\x1B[9;2u");
    expect(press("Space", " ", { shift: true })).toBe("\x1B[32;2u");
    expect(
      press("KeyA", "A", { shift: true, ctrl: true, unshifted: "a" })
    ).toBe("\x1B[97;6u");
    term.write(utf8("\x1B[<u"));
  }
  expect(press("Escape", "Escape")).toBe("\x1B");
  term.write(utf8("\x1B[>11u"));
  expect(press("Quote", '"', { shift: true, unshifted: "\u00E6" })).toBe(
    "\x1B[230;2u"
  );
  term.write(utf8("\x1B[=15u"));
  expect(press("Quote", '"', { shift: true, unshifted: "\u00E6" })).toBe(
    "\x1B[230:34:39;2u"
  );
  term.write(utf8("\x1B[=31u"));
  expect(press("Quote", '"', { shift: true, unshifted: "\u00E6" })).toBe(
    "\x1B[230:34:39;2;34u"
  );
  expect(
    press("Digit8", "[", { alt: true, altComposed: true, unshifted: "8" })
  ).toBe("\x1B[56;;91u");
  term.write(utf8("\x1B[<u"));
  keys.free();
  term.free();
});

test("terminal modes and dimensions follow writes and resizes", () => {
  const term = engine.terminalNew(10, 2);
  expect(term.mode(2004)).toBe(false);
  term.write(utf8("\x1B[?2004h"));
  expect(term.mode(2004)).toBe(true);
  term.resize(20, 4);
  expect([term.cols, term.rows]).toEqual([20, 4]);
  term.free();
});

test("the viewport scrolls through the history and stays there while output arrives", () => {
  const term = engine.terminalNew(10, 3);
  term.write(utf8("l1\r\nl2\r\nl3\r\nl4\r\nl5\r\nl6"));
  const render = new RenderState(engine);
  const rows = (frame: ReturnType<RenderState["update"]>) =>
    frame.lines.map((l) =>
      l.cells
        .map((c) => c.text || " ")
        .join("")
        .trimEnd()
    );
  expect(render.update(term).scrollbar).toEqual({
    total: 6,
    offset: 3,
    len: 3,
  });
  render.clean();

  term.scroll(-2);
  let frame = render.update(term);
  render.clean();
  expect(frame.full).toBe(true);
  expect(rows(frame)).toEqual(["l2", "l3", "l4"]);
  expect(frame.cursor).toBeUndefined();
  expect(frame.scrollbar).toEqual({ total: 6, offset: 1, len: 3 });

  term.write(utf8("\r\nl7\r\nl8"));
  frame = render.update(term);
  render.clean();
  expect(frame.lines).toEqual([]);
  expect(frame.scrollbar).toEqual({ total: 8, offset: 1, len: 3 });

  term.scroll("top");
  expect(term.scrollbar.offset).toBe(0);
  term.scroll("bottom");
  frame = render.update(term);
  render.clean();
  expect(rows(frame)).toEqual(["l6", "l7", "l8"]);
  expect(frame.scrollbar).toEqual({ total: 8, offset: 5, len: 3 });

  expect(term.alternate).toBe(false);
  term.write(utf8("\x1B[?1049h"));
  expect(term.alternate).toBe(true);
  expect(term.scrollbar).toEqual({ total: 3, offset: 0, len: 3 });
  term.scroll(-2);
  expect(term.scrollbar.offset).toBe(0);
  render.free();
  term.free();
});

test("a selection drags by cells, words and lines, copies wrapped lines whole, and follows output", () => {
  const term = engine.terminalNew(10, 3);
  term.write(utf8("one two\r\nthree four five"));
  const gesture = new SelectionGesture(engine);
  const render = new RenderState(engine);
  render.update(term);
  render.clean();

  expect(gesture.press(term, { x: 0.2, y: 0.5 }, 1000)).toBeUndefined();
  expect(gesture.drag(term, { x: 0.4, y: 0.5 })).toBeUndefined();
  const drag = gesture.drag(term, { x: 2.6, y: 2.5 });
  expect(drag).toBeDefined();
  term.select(drag);
  gesture.release(term, { x: 2.6, y: 2.5 });
  expect(term.selected).toBe(true);
  expect(term.selectionText()).toBe("one two\nthree four fi");
  const frame = render.update(term);
  render.clean();
  expect(frame.lines.map((l) => l.selection)).toEqual([
    [0, 9],
    [0, 9],
    [0, 2],
  ]);

  term.write(utf8("\r\nsix"));
  expect(term.selectionText()).toBe("one two\nthree four fi");
  expect(render.update(term).lines.map((l) => l.selection)).toEqual([
    [0, 9],
    [0, 2],
    undefined,
  ]);
  render.clean();

  const at = { x: 1.5, y: 0.5 };
  gesture.press(term, at, 5000);
  gesture.release(term, at);
  term.select(gesture.press(term, at, 5100));
  expect(term.selectionText()).toBe("three");
  gesture.release(term, at);
  term.select(gesture.press(term, at, 5200));
  expect(term.selectionText()).toBe("three four five");
  gesture.release(term, at);

  term.select(undefined);
  expect(term.selected).toBe(false);
  expect(term.selectionText()).toBeUndefined();
  expect(
    render.update(term).lines.every((l) => l.selection === undefined)
  ).toBe(true);
  gesture.free(term);
  render.free();
  term.free();
});

test("scrollback budget lifts for cross-target page growth and stays bounded afterward", () => {
  const fresh = engine.terminalNew(20, 5);
  expect(fresh.primaryResidentBytes).toBeGreaterThan(0);
  fresh.setScrollbackMaxBytes(0);
  expect(fresh.scrollbackMaxBytes).toBe(0);
  fresh.setScrollbackMaxBytes(undefined);
  expect(fresh.scrollbackMaxBytes).toBeUndefined();
  fresh.setScrollbackMaxBytes(1_234_567);
  expect(fresh.scrollbackMaxBytes).toBe(1_234_567);
  fresh.free();

  const bytes = readFileSync(`${here}fixtures/scrollback-small.ghostsnp`);
  const decoder = new Decoder(engine, bytes.length);
  decoder.push(bytes);
  decoder.ready();
  decoder.drainPages();
  const oneShot = decoder.release()!;
  const oneShotBudget = oneShot.scrollbackMaxBytes!;
  expect(oneShotBudget).toBeGreaterThan(3 * 409_600);
  expect(oneShotBudget).toBeGreaterThanOrEqual(oneShot.primaryResidentBytes);
  oneShot.write(utf8("more output\r\n".repeat(4000)));
  expect(oneShot.primaryResidentBytes).toBeLessThanOrEqual(oneShotBudget);
  oneShot.free();

  const streaming = new Decoder(engine, bytes.length);
  streaming.push(bytes);
  const term = streaming.ready()!;
  expect(term.scrollbackMaxBytes).toBeUndefined();
  term.write(utf8("live output\r\n".repeat(4000)));
  streaming.drainPages();
  const restored = streaming.release()!;
  expect(restored.scrollbackMaxBytes).toBe(oneShotBudget);
  expect(restored.primaryResidentBytes).toBeLessThanOrEqual(oneShotBudget);
  restored.free();

  const partial = new Decoder(engine, bytes.length);
  partial.push(bytes.subarray(0, readyEnd(bytes)));
  partial.ready();
  const abandoned = partial.release()!;
  expect(abandoned.scrollbackMaxBytes).toBe(3 * 409_600);
  abandoned.free();
});

test("mouse encoder classifies tracking modes and encodes SGR events", () => {
  const term = engine.terminalNew(20, 10);
  const mouse = new MouseEncoder(engine);
  const cell = { width: 10, height: 20 };
  const input = (
    action: "press" | "release" | "motion",
    x: number,
    y: number,
    extra: {
      button?: "left" | "middle" | "right" | "four" | "five" | "six" | "seven";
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

  expect(term.mouseTracking).toBe(false);
  expect(mouse.tracking(term)).toBe("none");
  expect(
    text(mouse.encode(term, input("press", 3.2, 2.4, { button: "left" }), cell))
  ).toBe("");

  term.write(utf8("\x1B[?1006h"));
  expect(term.mouseTracking).toBe(false);
  expect(mouse.tracking(term)).toBe("none");

  term.write(utf8("\x1B[?1000h"));
  expect(term.mouseTracking).toBe(true);
  expect(mouse.tracking(term)).toBe("click");
  expect(
    text(mouse.encode(term, input("press", 3.2, 2.4, { button: "left" }), cell))
  ).toBe("\x1B[<0;4;3M");
  expect(
    text(
      mouse.encode(term, input("release", 3.2, 2.4, { button: "left" }), cell)
    )
  ).toBe("\x1B[<0;4;3m");
  expect(
    text(
      mouse.encode(term, input("press", 0.5, 0.5, { button: "middle" }), cell)
    )
  ).toBe("\x1B[<1;1;1M");
  expect(
    text(
      mouse.encode(term, input("press", 0.5, 0.5, { button: "right" }), cell)
    )
  ).toBe("\x1B[<2;1;1M");
  expect(
    text(
      mouse.encode(
        term,
        input("press", 0.5, 0.5, {
          button: "left",
          shift: true,
          alt: true,
          ctrl: true,
        }),
        cell
      )
    )
  ).toBe("\x1B[<28;1;1M");
  expect(
    text(
      mouse.encode(
        term,
        input("motion", 4.5, 2.5, { button: "left", anyButtonPressed: true }),
        cell
      )
    )
  ).toBe("");
  expect(
    text(mouse.encode(term, input("press", 3.2, 2.4, { button: "four" }), cell))
  ).toBe("\x1B[<64;4;3M");
  expect(
    text(mouse.encode(term, input("press", 3.2, 2.4, { button: "five" }), cell))
  ).toBe("\x1B[<65;4;3M");
  expect(
    text(mouse.encode(term, input("press", 3.2, 2.4, { button: "six" }), cell))
  ).toBe("\x1B[<66;4;3M");
  expect(
    text(
      mouse.encode(term, input("press", 3.2, 2.4, { button: "seven" }), cell)
    )
  ).toBe("\x1B[<67;4;3M");

  term.write(utf8("\x1B[?1002h"));
  expect(mouse.tracking(term)).toBe("drag");
  expect(text(mouse.encode(term, input("motion", 4.2, 2.4), cell))).toBe("");
  expect(
    text(
      mouse.encode(
        term,
        input("motion", 4.2, 2.4, { button: "left", anyButtonPressed: true }),
        cell
      )
    )
  ).toBe("\x1B[<32;5;3M");
  expect(
    text(
      mouse.encode(
        term,
        input("motion", 4.9, 2.9, { button: "left", anyButtonPressed: true }),
        cell
      )
    )
  ).toBe("");
  expect(
    text(
      mouse.encode(
        term,
        input("motion", 5.1, 2.4, { button: "left", anyButtonPressed: true }),
        cell
      )
    )
  ).toBe("\x1B[<32;6;3M");
  mouse.reset();
  expect(
    text(
      mouse.encode(
        term,
        input("motion", 5.1, 2.4, { button: "left", anyButtonPressed: true }),
        cell
      )
    )
  ).toBe("\x1B[<32;6;3M");

  term.write(utf8("\x1B[?1003h"));
  expect(mouse.tracking(term)).toBe("any");
  mouse.reset();
  expect(text(mouse.encode(term, input("motion", 6.2, 1.2), cell))).toBe(
    "\x1B[<35;7;2M"
  );
  expect(text(mouse.encode(term, input("motion", 6.8, 1.8), cell))).toBe("");
  expect(text(mouse.encode(term, input("motion", 7.1, 1.2), cell))).toBe(
    "\x1B[<35;8;2M"
  );

  term.write(utf8("\x1B[?1000h"));
  expect(mouse.tracking(term)).toBe("click");

  term.write(utf8("\x1B[?1002h\x1B[?1002l"));
  expect(mouse.tracking(term)).toBe("none");
  expect(
    text(mouse.encode(term, input("press", 1.2, 1.2, { button: "left" }), cell))
  ).toBe("");

  term.write(utf8("\x1B[?1000l\x1B[?1003l"));
  expect(term.mouseTracking).toBe(false);
  expect(mouse.tracking(term)).toBe("none");

  mouse.free();
  term.free();
});

test("row styles preserve wide flags, graphemes and independent blank backgrounds", () => {
  const term = engine.terminalNew(12, 2);
  const state = new RenderState(engine);
  try {
    term.write(
      utf8(
        "\x1B[1;38;2;10;20;30ma漢e\u0301b\x1B[0m\x1B[48;2;1;2;3m\x1B[2X\x1B[2C\x1B[48;2;4;5;6m\x1B[2X\x1B[0m\x1B[2Cz"
      )
    );
    const row = state.update(term).lines[0]!.cells;
    expect(row.slice(0, 5).map((c) => c.text)).toEqual([
      "a",
      "漢",
      "",
      "e\u0301",
      "b",
    ]);
    expect(row[1]!.flags).toBe(FLAG.BOLD | FLAG.WIDE);
    expect(row[2]!.flags & FLAG.SPACER).toBe(FLAG.SPACER);
    expect(row[3]).toMatchObject({ flags: FLAG.BOLD, fg: 0x0a_14_1e });
    expect(row.slice(5, 10).map((c) => c.bg)).toEqual([
      0x01_02_03,
      0x01_02_03,
      0x04_05_06,
      0x04_05_06,
      NO_COLOR,
    ]);
  } finally {
    state.free();
    term.free();
  }
});

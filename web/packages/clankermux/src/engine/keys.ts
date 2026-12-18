import type { Engine, Terminal } from "./terminal.ts";

/** A key event as the browser reports it. */
export interface KeyInput {
  /** `KeyboardEvent.code`, the physical key. */
  code: string;
  /** `KeyboardEvent.key`, the text or the key name. */
  key: string;
  action: "press" | "release" | "repeat";
  shift: boolean;
  ctrl: boolean;
  alt: boolean;
  meta: boolean;
  /** An input method is composing; the engine encodes nothing. */
  composing?: boolean;
  /** The character the key produces with no modifiers, from the layout
   * when the browser exposes it. */
  unshifted?: string;
  /** Alt (with Ctrl, for AltGr) composed `key` rather than modifying the
   * key: Option on macOS, AltGr elsewhere. The text is sent as typed. */
  altComposed?: boolean;
}

const MODS = { SHIFT: 1, CTRL: 1 << 1, ALT: 1 << 2, SUPER: 1 << 3 };

export function keyName(code: string): string {
  if (/^F\d+$/u.test(code)) {
    return code;
  }
  const stripped = code.startsWith("Key") ? code.slice(3) : code;
  return stripped
    .replaceAll(/([a-z])([A-Z0-9])/gu, "$1_$2")
    .replaceAll(/([0-9])([A-Z])/gu, "$1_$2")
    .toUpperCase();
}

export function isText(key: string): boolean {
  if (key.length === 0) {
    return false;
  }
  const cp = key.codePointAt(0)!;
  if (cp < 0x20 || cp === 0x7f) {
    return false;
  }
  return key.length === 1 || !/^[A-Z][A-Za-z0-9]+$/u.test(key);
}

function shiftProducedText(input: KeyInput, text: string): boolean {
  if (!input.shift || text === "") {
    return false;
  }
  const layoutUnknown = input.unshifted === undefined;
  if (layoutUnknown) {
    return text !== " ";
  }
  return text !== input.unshifted;
}

export class KeyEncoder {
  private readonly encoder: number;
  private readonly unidentified: number;

  readonly engine: Engine;
  constructor(engine: Engine) {
    this.engine = engine;

    this.unidentified = engine.enumValue("GhosttyKey", "UNIDENTIFIED");
    this.encoder = engine.construct("ghostty_key_encoder_new");
  }

  encode(term: Terminal, input: KeyInput): Uint8Array {
    const e = this.engine;
    e.check("ghostty_key_encoder_set_from_terminal", this.encoder, term.handle);
    const name = keyName(input.code);
    const key = e.hasEnumValue("GhosttyKey", name)
      ? e.enumValue("GhosttyKey", name)
      : this.unidentified;
    const composed = input.altComposed === true;
    const mods =
      (input.shift ? MODS.SHIFT : 0) |
      (input.ctrl && !composed ? MODS.CTRL : 0) |
      (input.alt && !composed ? MODS.ALT : 0) |
      (input.meta ? MODS.SUPER : 0);
    const text = isText(input.key) ? input.key : "";
    const utf8 = new TextEncoder().encode(text);
    return e.withBytes(utf8, (textPtr) => {
      const event = e.construct("ghostty_key_event_new");
      try {
        e.call(
          "ghostty_key_event_set_action",
          event,
          e.enumValue("GhosttyKeyAction", input.action.toUpperCase())
        );
        e.call("ghostty_key_event_set_key", event, key);
        e.call("ghostty_key_event_set_mods", event, mods);
        e.call(
          "ghostty_key_event_set_consumed_mods",
          event,
          shiftProducedText(input, text) ? MODS.SHIFT : 0
        );
        e.call(
          "ghostty_key_event_set_composing",
          event,
          input.composing === true ? 1 : 0
        );
        const string = e.pack("GhosttyString", {
          ptr: textPtr,
          len: utf8.length,
        });
        // The string is passed by value, which the wasm ABI passes by address.
        e.withBytes(string, (stringPtr) => {
          e.check("ghostty_key_event_set_utf8", event, stringPtr);
        });
        const base = input.unshifted ?? (text ? text.toLowerCase() : "");
        e.call(
          "ghostty_key_event_set_unshifted_codepoint",
          event,
          base ? base.codePointAt(0)! : 0
        );
        return e.growing("ghostty_key_encoder_encode", 64, (buf, cap, len) =>
          e.call(
            "ghostty_key_encoder_encode",
            this.encoder,
            event,
            buf,
            cap,
            len
          )
        );
      } finally {
        e.call("ghostty_key_event_free", event);
      }
    });
  }

  free(): void {
    this.engine.call("ghostty_key_encoder_free", this.encoder);
  }
}

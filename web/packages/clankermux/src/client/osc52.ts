const ESC = 0x1b;
const BEL = 0x07;
const CAN = 0x18;
const SUB = 0x1a;
const MAX_OSC = 1 << 20;
const PREFIX = "52;";

export interface ClipboardWrite {
  toClipboard: boolean;
  text: string;
}

type State = "text" | "esc" | "maybeOsc52" | "otherOsc";

export class Osc52Scanner {
  private state: State = "text";
  private payload: number[] = [];

  reset(): void {
    this.state = "text";
    this.payload = [];
  }

  feed(bytes: Uint8Array): ClipboardWrite[] {
    const writes: ClipboardWrite[] = [];
    for (let at = 0; at < bytes.length; at++) {
      const b = bytes[at]!;
      switch (this.state) {
        case "text": {
          at = bytes.indexOf(ESC, at);
          if (at < 0) {
            return writes;
          }
          this.state = "esc";
          break;
        }
        case "esc": {
          if (b === 0x5d) {
            this.state = "maybeOsc52";
          } else {
            this.state = b === ESC ? "esc" : "text";
          }
          break;
        }
        case "maybeOsc52":
        case "otherOsc": {
          if (b === BEL) {
            this.finish(writes);
          } else if (b === ESC) {
            this.finish(writes);
            this.state = "esc";
          } else if (b === CAN || b === SUB) {
            this.reset();
          } else if (this.state === "maybeOsc52") {
            const { length } = this.payload;
            if (
              (length < PREFIX.length && b !== PREFIX.codePointAt(length)) ||
              length === MAX_OSC
            ) {
              this.state = "otherOsc";
              this.payload = [];
            } else {
              this.payload.push(b);
            }
          }
          break;
        }
      }
    }
    return writes;
  }

  private finish(writes: ClipboardWrite[]): void {
    const collected = this.state === "maybeOsc52";
    const payload = new TextDecoder().decode(Uint8Array.from(this.payload));
    this.reset();
    if (!collected) {
      return;
    }
    const match = /^52;([^;]*);(.*)$/su.exec(payload);
    if (!match || match[2] === "?") {
      return;
    }
    const bytes = base64(match[2]!);
    if (bytes === undefined) {
      return;
    }
    writes.push({
      toClipboard: isClipboardSelection(match[1]!),
      text: new TextDecoder().decode(bytes),
    });
  }
}

function isClipboardSelection(selection: string): boolean {
  return selection === "" || selection.includes("c");
}

function base64(text: string): Uint8Array | undefined {
  let binary: string;
  try {
    binary = atob(text.replaceAll(/\s+/gu, ""));
  } catch {
    return undefined;
  }
  return Uint8Array.from(binary, (c) => c.codePointAt(0)!);
}

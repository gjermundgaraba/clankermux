import { Terminal } from "./terminal.ts";
import type { Engine } from "./terminal.ts";

const MAGIC_LEN = 8;
const VERSION_LEN = 2;
const ENVELOPE_LEN = MAGIC_LEN + VERSION_LEN;

const TAG_LEN = 2;
const PAYLOAD_LENGTH_LEN = 4;
const CRC32C_LEN = 4;
const RECORD_HEADER_LEN = TAG_LEN + PAYLOAD_LENGTH_LEN + CRC32C_LEN;

const TAG_PAGE = 3;
const TAG_READY = 5;
const TAG_FINISH = 6;
/** The record tags the wasm build decodes. It has no Kitty graphics, so it
 * skips Kitty records (tags 8 to 10) whole, as it does any unknown record. */
const LAST_KNOWN_TAG = 7;

function recordAt(
  buf: Uint8Array,
  len: number,
  pos: number
): [number, number] | undefined {
  if (pos + RECORD_HEADER_LEN > len) {
    return undefined;
  }
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const tag = view.getUint16(pos, true);
  const payload = view.getUint32(pos + TAG_LEN, true);
  const end = pos + RECORD_HEADER_LEN + payload;
  return end <= len ? [tag, end] : undefined;
}

export function readyEnd(
  buf: Uint8Array,
  len = buf.length
): number | undefined {
  let pos = ENVELOPE_LEN;
  for (;;) {
    const record = recordAt(buf, len, pos);
    if (!record) {
      return undefined;
    }
    if (record[0] === TAG_READY) {
      return record[1];
    }
    [, pos] = record;
  }
}

/** Where the step one decoder `next` call takes ends, from the first record
 * it has not returned: just past the next PAGE or FINISH. After a PAGE the
 * decoder also reads the next known record header, which must be buffered
 * too and starts the next step. */
export function stepEnd(
  buf: Uint8Array,
  start: number,
  len = buf.length
): number | undefined {
  let pos = start;
  for (;;) {
    const record = recordAt(buf, len, pos);
    if (!record) {
      return undefined;
    }
    const [tag, end] = record;
    if (tag === TAG_FINISH) {
      return end;
    }
    if (tag === TAG_PAGE) {
      return afterPage(buf, len, end);
    }
    pos = end;
  }
}

function afterPage(
  buf: Uint8Array,
  len: number,
  start: number
): number | undefined {
  let pos = start;
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  for (;;) {
    if (pos + RECORD_HEADER_LEN > len) {
      return undefined;
    }
    const tag = view.getUint16(pos, true);
    if (tag >= 1 && tag <= LAST_KNOWN_TAG) {
      return pos;
    }
    const record = recordAt(buf, len, pos);
    if (!record) {
      return undefined;
    }
    [, pos] = record;
  }
}

export class Decoder {
  private readonly buffer: number;
  private decoder: number;
  private filled = 0;
  private consumed = 0;
  private term: Terminal | undefined;
  private complete = false;
  private declaredScrollback: number | undefined;
  private restoredBytes = 0;
  private historyPages = 0;

  readonly engine: Engine;
  readonly capacity: number;
  constructor(engine: Engine, capacity: number) {
    this.engine = engine;
    this.capacity = capacity;

    this.buffer = engine.alloc(capacity);
    engine.memory.fill(0, this.buffer, this.buffer + capacity);
    this.decoder = engine.construct(
      "ghostty_snapshot_decoder_new_buf",
      this.buffer,
      capacity
    );
  }

  setMaxContinuationBytes(max: number): void {
    this.engine.scratch(4, (value) => {
      this.engine.view.setUint32(value, max, true);
      this.engine.check(
        "ghostty_snapshot_decoder_set",
        this.decoder,
        this.engine.enumValue(
          "GhosttySnapshotDecoderOption",
          "MAX_CONTINUATION_BYTES"
        ),
        value
      );
    });
  }

  push(bytes: Uint8Array): void {
    if (this.filled + bytes.length > this.capacity) {
      throw new Error(`snapshot exceeds its declared ${this.capacity} bytes`);
    }
    this.engine.memory.set(bytes, this.buffer + this.filled);
    this.filled += bytes.length;
  }

  private get source(): Uint8Array {
    return this.engine.memory.subarray(
      this.buffer,
      this.buffer + this.capacity
    );
  }

  readyAvailable(): boolean {
    return readyEnd(this.source, this.filled) !== undefined;
  }

  stepAvailable(): boolean {
    return (
      !this.complete &&
      stepEnd(this.source, this.consumed, this.filled) !== undefined
    );
  }

  ready(): Terminal {
    const end = readyEnd(this.source, this.filled);
    if (end === undefined) {
      throw new Error("READY not buffered");
    }
    this.term = new Terminal(
      this.engine,
      this.engine.take("ghostty_snapshot_decoder_ready", this.decoder)
    );
    this.consumed = end;
    const declared = this.term.scrollbackMaxBytes;
    if (declared !== undefined && declared > 0) {
      this.declaredScrollback = declared;
      this.restoredBytes = this.term.primaryResidentBytes;
      this.term.setScrollbackMaxBytes(undefined);
    }
    return this.term;
  }

  nextPage(): boolean {
    const end = stepEnd(this.source, this.consumed, this.filled);
    if (end === undefined) {
      throw new Error("next page not buffered");
    }
    const before =
      this.declaredScrollback === undefined
        ? 0
        : this.term!.primaryResidentBytes;
    const page = this.engine.present(
      "ghostty_snapshot_decoder_next",
      this.decoder
    );
    this.consumed = end;
    if (page) {
      this.historyPages += 1;
      if (this.declaredScrollback !== undefined) {
        const after = this.term!.primaryResidentBytes;
        if (after > before) {
          this.restoredBytes += after - before;
        }
      }
    } else {
      this.complete = true;
      this.restoreScrollbackBudget();
    }
    return page;
  }

  terminal(): Terminal | undefined {
    return this.term;
  }

  finished(): boolean {
    return this.complete;
  }

  release(): Terminal | undefined {
    this.restoreScrollbackBudget();
    const { term } = this;
    this.term = undefined;
    this.free();
    return term;
  }

  private restoreScrollbackBudget(): void {
    if (this.declaredScrollback === undefined || !this.term) {
      return;
    }
    const budget =
      this.historyPages > 0
        ? Math.max(this.declaredScrollback, this.restoredBytes)
        : this.declaredScrollback;
    this.declaredScrollback = undefined;
    this.term.setScrollbackMaxBytes(budget);
  }

  free(): void {
    if (this.decoder === 0) {
      return;
    }
    this.engine.call("ghostty_snapshot_decoder_free", this.decoder);
    this.engine.free(this.buffer, this.capacity);
    this.decoder = 0;
    this.term?.free();
    this.term = undefined;
  }
}

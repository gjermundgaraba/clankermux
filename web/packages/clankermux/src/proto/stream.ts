import { HEADER_LEN, parseHeader } from "./frame.ts";

const EMPTY = new Uint8Array(0);

/**
 * Splits an ordered byte stream into frames, for carriers that are not
 * message-oriented (a Unix or TCP socket). One call to `feed` per chunk;
 * each complete frame comes back as its own bytes, header included.
 */
export class StreamFramer {
  private buffer = EMPTY;
  private used = 0;
  private readonly maxFrame: number;

  constructor(maxFrame: number) {
    this.maxFrame = maxFrame;
  }

  feed(chunk: Uint8Array): Uint8Array[] {
    const size = this.used + chunk.length;
    if (size > this.buffer.length) {
      const next = new Uint8Array(Math.max(size, 2 * this.used));
      next.set(this.buffer);
      this.buffer = next;
    }
    this.buffer.set(chunk, this.used);

    const frames: Uint8Array[] = [];
    let pos = 0;
    while (size - pos >= HEADER_LEN) {
      const header = parseHeader(
        this.buffer.subarray(pos, size),
        this.maxFrame
      );
      const end = pos + HEADER_LEN + header.length;
      if (end > size) {
        break;
      }
      frames.push(
        pos === 0 && end === this.buffer.length
          ? this.buffer
          : this.buffer.slice(pos, end)
      );
      pos = end;
    }
    this.used = size - pos;
    if (pos > 0) {
      this.buffer = this.used === 0 ? EMPTY : this.buffer.slice(pos, size);
    }
    return frames;
  }
}

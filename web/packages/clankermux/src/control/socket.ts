import type { SocketClose, Transport } from "../client/connection.ts";
import { StreamFramer } from "../proto/index.ts";
import { connectControl } from "./client.ts";
import type { ControlClient, ControlOptions } from "./client.ts";

const DEFAULT_MAX_FRAME = 16 * 1024 * 1024;

/** Minimal duplex byte stream accepted by `UnixSocketTransport` (`node:net`'s
 * `Socket` satisfies it). */
export interface ByteSocket {
  on(event: "data", listener: (chunk: Uint8Array) => void): unknown;
  on(event: "close", listener: () => void): unknown;
  on(event: "error", listener: (err: Error) => void): unknown;
  write(data: Uint8Array): unknown;
  destroy(): unknown;
}

interface ConnectableSocket extends ByteSocket {
  once(event: "connect", listener: () => void): unknown;
  once(event: "error", listener: (err: Error) => void): unknown;
  off(event: "connect", listener: () => void): unknown;
  off(event: "error", listener: (err: Error) => void): unknown;
}

interface NodeNet {
  connect(path: string): ConnectableSocket;
}

export interface SocketConnectOptions extends ControlOptions {
  /** Maximum frame payload bytes accepted by the stream framer; 16 MiB by
   * default. `Connection` still enforces the server's `limits.max_frame`. */
  maxFrame?: number;
}

/**
 * `Transport` framing a byte-stream socket (such as Node's `net.Socket`)
 * with clankermux's wire header.
 */
export class UnixSocketTransport implements Transport {
  private readonly socket: ByteSocket;
  private readonly framer: StreamFramer;
  private readonly queued: Uint8Array[] = [];
  private closed = false;
  private messageHandler: ((bytes: Uint8Array) => void) | undefined;
  private closeHandler: ((close?: SocketClose) => void) | undefined;

  constructor(socket: ByteSocket, maxFrame = DEFAULT_MAX_FRAME) {
    this.socket = socket;
    this.framer = new StreamFramer(maxFrame);
    socket.on("data", (chunk) => {
      let frames: Uint8Array[];
      try {
        frames = this.framer.feed(chunk);
      } catch {
        this.deliver(new Uint8Array(0));
        this.close();
        return;
      }
      for (const frame of frames) {
        this.deliver(frame);
      }
    });
    socket.on("close", () => {
      if (this.closed) {
        return;
      }
      this.closed = true;
      this.closeHandler?.();
    });
    socket.on("error", () => undefined);
  }

  /** Connects to a Unix domain socket at `path` using `node:net`. */
  static async connect(
    path: string,
    maxFrame = DEFAULT_MAX_FRAME
  ): Promise<UnixSocketTransport> {
    // Variable specifier keeps non-Node bundlers from statically resolving `node:net`.
    const specifier = "node:net";
    const net = (await import(specifier)) as NodeNet;
    return await new Promise((resolve, reject) => {
      const socket = net.connect(path);
      const onConnect = () => {
        socket.off("error", onError);
        resolve(new UnixSocketTransport(socket, maxFrame));
      };
      function onError(err: Error) {
        socket.off("connect", onConnect);
        reject(err);
      }
      socket.once("connect", onConnect);
      socket.once("error", onError);
    });
  }

  get onMessage(): ((bytes: Uint8Array) => void) | undefined {
    return this.messageHandler;
  }

  set onMessage(handler: ((bytes: Uint8Array) => void) | undefined) {
    this.messageHandler = handler;
    while (this.queued.length > 0 && this.messageHandler) {
      const frame = this.queued.shift()!;
      this.messageHandler(frame);
    }
  }

  get onClose(): ((close?: SocketClose) => void) | undefined {
    return this.closeHandler;
  }

  set onClose(handler: ((close?: SocketClose) => void) | undefined) {
    this.closeHandler = handler;
    if (this.closed && handler) {
      queueMicrotask(() => {
        if (this.closeHandler === handler) {
          handler();
        }
      });
    }
  }

  send(bytes: Uint8Array): void {
    if (this.closed) {
      return;
    }
    this.socket.write(bytes);
  }

  close(): void {
    this.socket.destroy();
  }

  private deliver(frame: Uint8Array): void {
    if (this.messageHandler) {
      this.messageHandler(frame);
    } else {
      this.queued.push(frame);
    }
  }
}

/**
 * Connects to a clankermux server's Unix socket at `path` and returns a
 * `ControlClient` ready for control requests.
 */
export async function connectSocket(
  path: string,
  options: SocketConnectOptions = {}
): Promise<ControlClient> {
  const transport = await UnixSocketTransport.connect(path, options.maxFrame);
  try {
    return await connectControl(transport, options);
  } catch (error) {
    transport.close();
    throw error;
  }
}

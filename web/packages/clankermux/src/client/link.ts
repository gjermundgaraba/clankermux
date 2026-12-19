import type {
  ClosedReason,
  ErrorCode,
  ErrorMessage,
  Exit,
  Session,
} from "../proto/index.ts";
import type { Attachment } from "./attachment.ts";
import { ClientError } from "./connection.ts";
import type { Connection, SocketClose } from "./connection.ts";

export type { SocketClose } from "./connection.ts";

/** Why the link to the session ended. `closed`: the connection closed
 * (not a `CLOSED` frame, which the worker does not wait for when it
 * detaches); `removed`, `stopping` and `detached` (another client's
 * `detach`): the server's `CLOSED`; `exited`:
 * the session's program exited; `no_such_session` and `engine_mismatch`:
 * an `OPEN` refused; `error`: any other error, the server's or the
 * client's own. */
export type LinkEnd =
  | "closed"
  | "removed"
  | "stopping"
  | "detached"
  | "exited"
  | "no_such_session"
  | "engine_mismatch"
  | "error";

/** A terminal's link to its session, through the client's connection and
 * the terminal's attachment. */
export type Link =
  /** Opening a connection; `attempt` counts from 1 and starts again once
   * a server answers. */
  | { state: "connecting"; attempt: number }
  /** Connected, and showing `session` as `ATTACHED` described it (its
   * `status` may be `restored` or `exited`), or attached to none. */
  | {
      state: "connected";
      session: Session | undefined;
      /** Only on the client's link: discovery is unavailable on this connection. */
      sessionScoped?: true;
    }
  /** The link ended. `code` and `message` are the error's, when there is
   * one, and `message` the reason a `detach` gave; `exit` is the
   * program's, for `exited`; `close` is the WebSocket's `{ code, reason }`,
   * for `closed`. `retry`: the worker reconnects or attaches again by
   * itself, so `connecting` or `connected` follows; otherwise nothing does
   * until the page reconnects or attaches. */
  | {
      state: "ended";
      reason: LinkEnd;
      code?: ErrorCode;
      message?: string;
      exit?: Exit;
      close?: SocketClose;
      retry: boolean;
    };

const UNRETRYABLE_OPEN_ERRORS = new Set<ErrorMessage["code"]>([
  "no_such_session",
  "engine_mismatch",
  "invalid_request",
]);

function linkEnd(code: ErrorCode): LinkEnd {
  return code === "no_such_session" || code === "engine_mismatch"
    ? code
    : "error";
}

type Ended = Extract<Link, { state: "ended" }>;

export function endedWith(err: unknown, retry: boolean): Ended {
  const server = err instanceof ClientError ? err.server : undefined;
  return server
    ? {
        state: "ended",
        reason: linkEnd(server.code),
        code: server.code,
        message: server.message,
        retry,
      }
    : {
        state: "ended",
        reason: "error",
        message: err instanceof Error ? err.message : String(err),
        retry,
      };
}

export function closedLink(
  close: SocketClose | undefined,
  retry: boolean
): Link {
  return { state: "ended", reason: "closed", ...(close && { close }), retry };
}

export function engineMismatchLink(message: string): Link {
  return {
    state: "ended",
    reason: "engine_mismatch",
    code: "engine_mismatch",
    message,
    retry: false,
  };
}

function closedWith(reason: ClosedReason, message: string | undefined): Link {
  return {
    state: "ended",
    reason,
    ...(message !== undefined && { message }),
    retry: reason === "stopping",
  };
}

export interface Open {
  conn: Connection;
  channel: number;
  fresh: Attachment;
}

export interface Line {
  session: string;
  attachment: Attachment;
  channel: number;
  conn: Connection;
}

export type MountSnapshot =
  | { value: "none"; link: Link | undefined }
  | { value: "waiting"; session: string; attachment: Attachment | undefined }
  | { value: "opening"; line: Line }
  | { value: "attached"; line: Line; described: Session | undefined }
  | { value: "exited"; line: Line; exit: Exit | undefined }
  | {
      value: "closed";
      line: Line;
      reason: "stopping" | "closed";
      message: string | undefined;
    }
  | { value: "backoff"; session: string; ended: Ended }
  | { value: "disposed" };

export type MountEvent =
  | { type: "hub.live"; open: Open }
  | { type: "hub.down" }
  | { type: "page.attach"; session: string; open: Open | undefined }
  | { type: "page.detach"; live: boolean }
  | { type: "page.unmount" }
  | { type: "reopen.due"; open: Open | undefined }
  | AttachmentEvent;

type AttachmentEvent =
  | { type: "frame.screen" | "frame.resumed"; session: Session | undefined }
  | { type: "frame.exited"; exit: Exit | undefined }
  | { type: "frame.closed"; reason: ClosedReason; message: string | undefined }
  | { type: "frame.error"; error: ErrorMessage; endsAttachment: boolean }
  | { type: "attachment.threw"; error: unknown };

export const initialMount: MountSnapshot = { value: "none", link: undefined };
const connected: MountSnapshot = {
  value: "none",
  link: { state: "connected", session: undefined },
};

function attach(
  session: string,
  open: Open | undefined,
  previous?: Attachment
): MountSnapshot {
  if (!open) {
    return { value: "waiting", session, attachment: undefined };
  }
  const { channel, conn, fresh } = open;
  const attachment = previous?.engine === fresh.engine ? previous : fresh;
  return { value: "opening", line: { session, attachment, channel, conn } };
}

function failed(session: string, ended: Ended): MountSnapshot {
  return ended.retry
    ? { value: "backoff", session, ended }
    : { value: "none", link: ended };
}

export function transition(
  snapshot: MountSnapshot,
  event: MountEvent
): MountSnapshot {
  if (snapshot.value === "disposed") {
    return snapshot;
  }
  switch (event.type) {
    case "page.unmount": {
      return { value: "disposed" };
    }
    case "page.detach": {
      if (snapshot.value === "none") {
        return snapshot;
      }
      return event.live ? connected : initialMount;
    }
    case "page.attach": {
      if (
        snapshot.value === "waiting" &&
        !snapshot.attachment &&
        !event.open &&
        snapshot.session === event.session
      ) {
        return snapshot;
      }
      return attach(event.session, event.open);
    }
    case "reopen.due": {
      return snapshot.value === "backoff"
        ? attach(snapshot.session, event.open)
        : snapshot;
    }
    case "hub.live": {
      if (snapshot.value === "none") {
        return connected;
      }
      if (snapshot.value === "waiting" || snapshot.value === "backoff") {
        return attach(snapshot.session, event.open, attachmentOf(snapshot));
      }
      return snapshot;
    }
    case "hub.down": {
      if (snapshot.value === "none") {
        return initialMount;
      }
      if ("line" in snapshot) {
        const { session, attachment } = snapshot.line;
        return { value: "waiting", session, attachment };
      }
      return snapshot;
    }
    default: {
      return applyAttachment(snapshot, event);
    }
  }
}

function applyAttachment(
  snapshot: MountSnapshot,
  event: AttachmentEvent
): MountSnapshot {
  if (!("line" in snapshot) || snapshot.value === "closed") {
    return snapshot;
  }
  const { line } = snapshot;
  switch (event.type) {
    case "frame.screen":
    case "frame.resumed": {
      if (
        snapshot.value === "attached" &&
        snapshot.described === event.session
      ) {
        return snapshot;
      }
      return event.type === "frame.screen" || snapshot.value === "opening"
        ? { value: "attached", line, described: event.session }
        : snapshot;
    }
    case "frame.exited": {
      return snapshot.value === "attached"
        ? { value: "exited", line, exit: event.exit }
        : snapshot;
    }
    case "frame.closed": {
      const { reason, message } = event;
      return reason === "removed" || reason === "detached"
        ? { value: "none", link: closedWith(reason, message) }
        : { value: "closed", line, reason, message };
    }
    case "frame.error": {
      if (!event.endsAttachment) {
        return snapshot;
      }
      const retry = !UNRETRYABLE_OPEN_ERRORS.has(event.error.code);
      return failed(
        line.session,
        endedWith(ClientError.fromServer(event.error), retry)
      );
    }
    default: {
      const desync =
        event.error instanceof ClientError && event.error.kind === "desync";
      return failed(line.session, endedWith(event.error, desync));
    }
  }
}

export function lineOf(snapshot: MountSnapshot): Line | undefined {
  return "line" in snapshot ? snapshot.line : undefined;
}

export function attachmentOf(snapshot: MountSnapshot): Attachment | undefined {
  return snapshot.value === "waiting"
    ? snapshot.attachment
    : lineOf(snapshot)?.attachment;
}

export function linkOf(snapshot: MountSnapshot): Link | undefined {
  switch (snapshot.value) {
    case "none": {
      return snapshot.link;
    }
    case "attached": {
      return { state: "connected", session: snapshot.described };
    }
    case "exited": {
      const { exit } = snapshot;
      return {
        state: "ended",
        reason: "exited",
        ...(exit && { exit }),
        retry: false,
      };
    }
    case "closed": {
      return closedWith(snapshot.reason, snapshot.message);
    }
    case "backoff": {
      return snapshot.ended;
    }
    default: {
      return undefined;
    }
  }
}

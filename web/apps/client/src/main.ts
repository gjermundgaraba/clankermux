import { ClientError, connect } from "@gjermundgaraba/clankermux";
import type { Link, Session } from "@gjermundgaraba/clankermux";

function element<T extends HTMLElement>(
  selector: string,
  kind: new () => T
): T {
  const value = document.querySelector(selector);
  if (!(value instanceof kind)) {
    throw new TypeError(`Missing ${selector}`);
  }
  return value;
}

const canvas = element("#screen", HTMLCanvasElement);
const container = element("#terminal", HTMLElement);
const sessionsSelect = element("#sessions", HTMLSelectElement);
const newButton = element("#new", HTMLButtonElement);
const endButton = element("#end", HTMLButtonElement);
const removeButton = element("#remove", HTMLButtonElement);
const schemeSelect = element("#scheme", HTMLSelectElement);
const status = element("#status", HTMLElement);
const linkText = element("#link", HTMLElement);
const where = element("#where", HTMLElement);
const scrolled = element("#scrolled", HTMLElement);

const DEFAULT_WS_PORT = 7438;

const params = new URLSearchParams(location.search);
const wsUrl =
  params.get("ws") ?? `wss://${location.hostname}:${DEFAULT_WS_PORT}/`;

const style = getComputedStyle(document.documentElement);

const client = await connect({
  worker: new Worker("./worker.js", { type: "module" }),
  wasm: "./ghostty-vt.wasm",
  url: wsUrl,
});
let current = params.get("session") ?? undefined;
const terminal = client.mount({
  canvas,
  container,
  session: current,
  font: style.getPropertyValue("--font").trim() || "14px monospace",
  colors: () => ({
    fg: style.getPropertyValue("--fg"),
    bg: style.getPropertyValue("--bg"),
    cursor: style.getPropertyValue("--cursor"),
  }),
  ackOnFocus: true,
});
terminal.onStatus((text) => {
  status.textContent = text;
});
terminal.onLink((link) => {
  linkText.textContent = describeLink(link);
});
terminal.onScroll((rows) => {
  scrolled.hidden = rows === 0;
  scrolled.textContent = `\u2191 ${rows} rows`;
});
let listed: Session[] | undefined;
client.onLink((link) => {
  if (link.state === "connected" && link.sessionScoped) {
    listed = undefined;
    showSessions();
  }
});
client.onSessions((sessions) => {
  const wasListed = listed?.some((s) => s.id === current) ?? false;
  listed = sessions;
  if (wasListed && !listed.some((s) => s.id === current)) {
    selectSession(undefined);
  } else {
    showSessions();
  }
});

function describeLink(link: Link): string {
  switch (link.state) {
    case "connecting": {
      return `connecting (${link.attempt})`;
    }
    case "connected": {
      return link.session
        ? `connected, ${link.session.status}`
        : "connected, no session";
    }
    default: {
      return `ended: ${link.reason}${link.code ? ` (${link.code})` : link.close ? ` (${link.close.code})` : ""}${link.retry ? ", retrying" : ""}`;
    }
  }
}

function failed(err: unknown) {
  status.textContent = String(err);
}

function showSessions(): void {
  const placeholder = new Option(
    listed ? "choose a session" : "shared session",
    ""
  );
  placeholder.disabled = true;
  sessionsSelect.replaceChildren(
    placeholder,
    ...(listed ?? []).map((s) => {
      const text = `${s.id.slice(0, 8)} ${s.label || s.title || s.argv.join(" ")} (${s.status})`;
      return new Option(text, s.id);
    })
  );
  const attached = listed?.find((s) => s.id === current);
  sessionsSelect.value = attached?.id ?? "";
  where.textContent = attached
    ? [attached.title, attached.pwd, `${attached.cols}\u00D7${attached.rows}`]
        .filter(Boolean)
        .join(" \u2014 ")
    : "";
  updateControls();
}

function updateControls(): void {
  const creating = container.inert;
  const disabled = creating || !listed;
  newButton.textContent = creating ? "Creating session…" : "New session";
  newButton.disabled = disabled;
  sessionsSelect.disabled = disabled;
  endButton.disabled = disabled || !current;
  removeButton.disabled = disabled || !current;
}

function selectSession(session: string | undefined): void {
  current = session;
  const url = new URL(location.href);
  if (session) {
    url.searchParams.set("session", session);
    status.textContent = "";
    linkText.textContent = "Attaching…";
    terminal.attach(session);
  } else {
    url.searchParams.delete("session");
    terminal.detach();
  }
  history.replaceState(null, "", url);
  showSessions();
}

sessionsSelect.onchange = () => {
  selectSession(sessionsSelect.value);
  terminal.focus();
};
async function createSession() {
  container.inert = true;
  updateControls();
  try {
    const session = await client.create(terminal.size());
    selectSession(session.id);
  } catch (error) {
    failed(error);
    return;
  } finally {
    container.inert = false;
    updateControls();
  }
  if (document.activeElement === document.body) {
    terminal.focus();
  }
}
newButton.onclick = () => {
  void createSession();
};
endButton.onclick = () => {
  if (current) {
    client.end(current).catch((error: unknown) => {
      if (!(error instanceof ClientError && error.code === "not_running")) {
        failed(error);
      }
    });
  }
};
removeButton.onclick = () => {
  if (current) {
    client.remove(current).catch(failed);
  }
};
schemeSelect.onchange = () => {
  if (schemeSelect.value) {
    document.documentElement.dataset.scheme = schemeSelect.value;
  } else {
    delete document.documentElement.dataset.scheme;
  }
};
terminal.focus();

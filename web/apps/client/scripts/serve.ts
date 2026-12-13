import { readFile } from "node:fs";
import { createServer } from "node:http";
import path from "node:path";
import { parseArgs } from "node:util";

const types = new Map([
  ["index.html", "text/html"],
  ["main.js", "text/javascript"],
  ["worker.js", "text/javascript"],
  ["main.js.map", "application/json"],
  ["worker.js.map", "application/json"],
  ["ghostty-vt.wasm", "application/wasm"],
]);

export function pageServer(dist = path.join(import.meta.dirname, "../dist")) {
  return createServer((req, res) => {
    const name = (req.url ?? "/").split("?")[0]!.slice(1) || "index.html";
    const type = types.get(name);
    if (!type) {
      res.writeHead(404).end();
      return;
    }
    readFile(path.join(dist, name), (error, data) => {
      if (error) {
        res.writeHead(404).end();
        return;
      }
      res.writeHead(200, { "content-type": type }).end(data);
    });
  });
}

if (import.meta.main) {
  const {
    values: { port, host },
  } = parseArgs({
    options: {
      port: { type: "string", default: "8787" },
      host: { type: "string", default: "127.0.0.1" },
    },
  });
  pageServer().listen(Number(port), host, () => {
    console.log(`http://${host}:${port}/`);
  });
}

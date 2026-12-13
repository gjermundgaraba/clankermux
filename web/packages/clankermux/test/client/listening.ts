import type { Readable } from "node:stream";

export function listeningOn(
  stderr: Readable,
  scheme: "ws" | "wss" = "wss"
): Promise<string> {
  return new Promise((resolve, reject) => {
    let seen = "";
    stderr.on("data", (chunk: Buffer) => {
      seen += chunk.toString();
      const url = /listening on (wss?:\/\/\S+)\n/u.exec(seen)?.[1];
      if (url && url.startsWith(`${scheme}:`)) {
        resolve(url);
      }
    });
    stderr.once("end", () => {
      reject(
        new Error(`server exited before it listened: ${JSON.stringify(seen)}`)
      );
    });
  });
}

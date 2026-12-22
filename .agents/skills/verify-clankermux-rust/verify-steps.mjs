import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";

import { stepEnd } from "../../../web/packages/clankermux/src/engine/decoder.ts";

const vectors = readFileSync(0, "utf8").trim().split("\n");
assert.equal(vectors.length, 612);
let checks = 0;
for (const row of vectors) {
  const [next, required, , , ...bytes] = row.split(" ").map(Number);
  const data = Uint8Array.from(bytes);
  for (let n = 0; n <= data.length; n++) {
    const expected = required > 0 && n >= required ? next : undefined;
    assert.equal(stepEnd(data.subarray(0, n), 3), expected, `${row} at ${n}`);
    checks++;
  }
}
console.log(`Web snapshot steps: ${checks} prefix checks`);

import { copyFileSync, mkdirSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import * as esbuild from "esbuild";

const root = fileURLToPath(new URL("..", import.meta.url));

export async function buildPage(
  outdir: string,
  html: string,
  main: string,
  watch = false
) {
  mkdirSync(outdir, { recursive: true });
  copyFileSync(html, path.join(outdir, "index.html"));
  copyFileSync(
    fileURLToPath(
      import.meta.resolve("@gjermundgaraba/clankermux/ghostty-vt.wasm")
    ),
    path.join(outdir, "ghostty-vt.wasm")
  );
  const options: esbuild.BuildOptions = {
    entryPoints: { main, worker: path.join(root, "src/worker.ts") },
    bundle: true,
    format: "esm",
    target: "es2022",
    outdir,
    sourcemap: true,
  };
  if (watch) {
    const context = await esbuild.context(options);
    await context.watch();
  } else {
    await esbuild.build(options);
  }
}

if (import.meta.main) {
  await buildPage(
    path.join(root, "dist"),
    path.join(root, "index.html"),
    path.join(root, "src/main.ts"),
    process.argv.includes("--watch")
  );
}

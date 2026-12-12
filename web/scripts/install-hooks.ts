import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, readdirSync } from "node:fs";

const hooks = "../.git/hooks";
if (
  existsSync("../.git/config") &&
  spawnSync("git", ["config", "--get", "core.hooksPath"]).status === 1 &&
  !(
    existsSync(hooks) &&
    readdirSync(hooks).some((name) => !name.endsWith(".sample"))
  )
) {
  execFileSync("git", ["config", "--local", "core.hooksPath", ".githooks"]);
}

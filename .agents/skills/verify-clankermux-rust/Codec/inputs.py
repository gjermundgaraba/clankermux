from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


registry = "registry+https://github.com/rust-lang/crates.io-index#"
libraries = {
    "serde": ("1.0.230", "alloc default derive serde_derive std"),
    "serde_core": ("1.0.230", "alloc result std"),
    "serde_derive": ("1.0.230", "default"),
    "serde_json": ("1.0.157", "alloc default indexmap preserve_order std"),
    "schemars": ("1.2.3", "default derive preserve_order schemars_derive std"),
    "indexmap": ("2.14.2", ""),
    "itoa": ("1.0.19", ""),
    "memchr": ("2.8.4", "alloc std"),
    "zmij": ("1.0.23", ""),
    "syn": ("3.0.10", "clone-impls default derive parsing printing proc-macro"),
}


def check(items, raw, release=False):
    proto, = (e for e in items if e["target"]["name"] == "proto")
    if proto["features"] or Path(proto["target"]["src_path"]) != repo / "crates/proto/src/lib.rs":
        raise SystemExit("Review the proto build and projected source")
    for name, (version, features) in libraries.items():
        extra = []
        if name == "serde_json" and raw:
            extra.append("raw_value")
        if release and name == "syn":
            extra.extend(["extra-traits", "full", "visit-mut"])
        if release and name == "memchr":
            extra.append("default")
        entry, = (e for e in items if e["target"]["name"] == name)
        identity = entry["pkg_id" if release else "package_id"]
        if identity != registry + name + "@" + version or sorted(entry["features"]) != sorted(features.split() + extra):
            raise SystemExit(f"Review {identity} features: {entry['features']}")


def artifacts(file, raw):
    lines = [json.loads(line) for line in Path(file).read_text().splitlines()]
    packages = [line for line in lines if line["reason"] == "compiler-artifact"]
    check(packages, raw)
    sources = {}
    snapshots = {
        "serde": "33bddec85c4ec3432fbb6b3bce948b8612c9bc0d2ff492bfac66d829d337fa4c",
        "serde_core": "3521dacc3413d5bedf9e612836cc612947c939a425d7848b3285eeaddd35fded",
        "serde_derive": "aeb60f54178a971864ea9878775fc3fd32a36af9ccd84fee88e8a62686f38c8f",
        "serde_json": "08ffd45b6de0a55162119e40d6805e603f69ed4c62bd12251439dee035880bce",
    }
    for name, expected in snapshots.items():
        artifact, = (pkg for pkg in packages if pkg["target"]["name"] == name)
        src = Path(artifact["target"]["src_path"]).resolve(strict=True).parent
        root = src.parent
        files = sorted([*src.rglob("*.rs"), root / "Cargo.toml", *root.glob("build.rs")])
        digest = sha256()
        for path in files:
            digest.update(path.relative_to(root).as_posix().encode() + bytes(1))
            digest.update(sha256(path.read_bytes()).digest())
        if digest.hexdigest() != expected:
            raise SystemExit(f"Review {name} inputs: {digest.hexdigest()}")
        sources[name] = src
    build, = (line for line in lines if line["reason"] == "build-script-executed"
              and line["package_id"] == registry + "serde_json@1.0.157")
    if build["cfgs"] != ['fast_arithmetic="64"']:
        raise SystemExit(f"Review serde_json build configuration: {build['cfgs']}")
    private = Path(build["out_dir"]) / "private.rs"
    if sha256(private.read_bytes()).hexdigest() != "8c0eb452a9d506de26dd56bb2d44e8e241f2fbf25ae2481c05a7886bdbcf05a7":
        raise SystemExit(f"Review {private}")
    return sources


repo = Path(sys.argv[1])
workflow = (repo / ".github/workflows/release.yml").read_text()
targets = re.findall(r"^ +\- target: (\S+)$", workflow, re.M)
if targets != ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin"]:
    raise SystemExit("Review release targets")
release = ["cargo", "build", "--release", "--locked", "-p", "clankermux", "--target"]
if [line.strip() for line in workflow.splitlines() if "cargo build" in line] != [' '.join(release) + ' "$TARGET"']:
    raise SystemExit("Review release build matrix")
for target in targets:
    graph = subprocess.check_output([
        *release, target,
        "--ignore-rust-version", "-Z", "unstable-options", "--unit-graph",
    ], cwd=repo)
    check([unit for unit in json.loads(graph)["units"] if unit["mode"] == "build"], True, True)
    print(f"{target} release: serde_json with preserve_order, raw_value")

normal = artifacts("build.json", False)
if normal != artifacts("codec.json", True):
    raise SystemExit("Expected both host builds to use the same Serde sources")
for name in ("serde_core", "serde_json"):
    Path(f"{name}-src").symlink_to(normal[name], target_is_directory=True)

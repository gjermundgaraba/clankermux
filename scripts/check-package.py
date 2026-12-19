import json
import os
import subprocess
import sys
import tarfile
from pathlib import Path

engine = Path("vendor/libghostty-vt")
web = Path("web/packages/clankermux")
license_text = Path("LICENSE").read_bytes()
shared = Path("licenses/engine.txt").read_bytes()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_cli(binary):
    native = Path("licenses/native.txt").read_bytes()
    expected = b"\n".join([license_text, shared, native])
    actual = subprocess.check_output([binary, "licenses"])
    require(actual == expected, "clankermux licenses differs from the source notices")

    tree = subprocess.check_output(
        [
            "cargo", "tree", "--locked", "-p", "clankermux",
            "--edges", "normal,no-proc-macro", "--prefix", "none",
        ],
        text=True,
    ).splitlines()
    name, version, *_ = tree[0].split()
    actual_version = subprocess.check_output([binary, "--version"], text=True).strip()
    require(actual_version == f"{name} {version[1:]}", "CLI version differs from Cargo")
    for package in set(tree[1:]):
        if " (" not in package:
            require(f"---- {package} |".encode() in native, f"Missing notice for {package}")
    rust = subprocess.check_output(["rustc", "--version"], text=True).split()[1]
    require(f"---- Rust {rust} |".encode() in native, f"Review Rust {rust} notices")

    inventory = json.loads((engine / "deps/libghostty-vt-third-party.json").read_bytes())
    for dep in inventory["third_party"]:
        if dep["use"] == "linked":
            identity = f"{dep['name']} {dep['version']}"
            notices = shared if dep["name"] == "uucode" else native
            require(f"---- {identity} ".encode() in notices.lower(), f"Missing notice for {identity}")
    simd = engine / "pkg/simdutf/vendor"
    require((simd / "LICENSE-MIT").read_bytes() in native, "Missing simdutf MIT notice")
    header = (simd / "simdutf.h").read_bytes()
    start = header.index(b"/* From\nhttps://github.com/endorno/pytorch/")
    end = header.index(b"*/", start) + 2
    require(header[start:end] in native, "Missing simdutf ISA detection notice")


def check_npm(tarball):
    with tarfile.open(tarball) as archive:
        def read(path):
            member = "package/" + path
            require(member in archive.getnames(), f"Missing npm file: {path}")
            return archive.extractfile(member).read()

        require(read("LICENSE") == license_text, "Wrong npm license")
        notices = Path("licenses/web.txt").read_bytes()
        typescript = json.loads(Path("web/node_modules/typescript/package.json").read_bytes())
        version = typescript["version"]
        require(f"---- TypeScript {version} ".encode() in notices, "Review TypeScript notices")
        require(read("THIRD-PARTY-NOTICES.txt") == shared + notices, "Wrong npm notices")
        wasm = "ghostty-vt.wasm"
        require(read(wasm) == (web / wasm).read_bytes(), "Packed WASM differs from the build")
        source = json.loads((web / "package.json").read_bytes())
        packed = json.loads(read("package.json"))
        for key in ("name", "version", "license"):
            require(packed[key] == source[key], f"Wrong npm {key}")
        require(packed["exports"] == source["publishConfig"]["exports"], "Wrong npm exports")
        for entry in packed["exports"].values():
            for path in [entry] if isinstance(entry, str) else entry.values():
                require(read(path.removeprefix("./")), f"Empty npm export: {path}")


_, kind, path = sys.argv
require((engine / "LICENSE").read_bytes() in shared, "Missing Ghostty license")
version = (engine / "LIB_VERSION").read_text().strip()
require(f"---- libghostty-vt {version} |".encode() in shared, "Review Ghostty notices")
zig = subprocess.check_output([os.getenv("ZIG", "zig"), "version"], text=True).strip()
require(f"---- Zig {zig} ".encode() in shared, "Review Zig notices")
{"cli": check_cli, "npm": check_npm}[kind](Path(path).resolve())

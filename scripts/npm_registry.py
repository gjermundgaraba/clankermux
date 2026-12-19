import base64
import hashlib
import json
import os
import sys
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen


def needs_publish(package, registry, tarball, dry_run):
    name, version = package["name"], package["version"]
    if registry["name"] != name or not isinstance(registry["versions"], dict):
        raise ValueError(f"Invalid registry metadata for {name}")
    versions = registry["versions"]
    if version not in versions:
        print(f"{name}@{version} is unpublished")
        return True
    digest = base64.b64encode(hashlib.sha512(tarball).digest()).decode()
    if versions[version]["dist"]["integrity"] == f"sha512-{digest}":
        print(f"{name}@{version} already matches the staged tarball")
        return False
    message = f"{name}@{version} has different bytes on npm. Bump the package version."
    if not dry_run:
        raise SystemExit(message)
    print(message)
    return False


if __name__ == "__main__":
    _, tarball = sys.argv
    package = json.loads(Path("web/packages/clankermux/package.json").read_text())
    url = f"https://registry.npmjs.org/{quote(package['name'], safe='@')}"
    with urlopen(url, timeout=30) as response:
        registry = json.load(response)
    dry_run = os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch"
    publish = needs_publish(package, registry, Path(tarball).read_bytes(), dry_run)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"publish={str(publish).lower()}", file=output)

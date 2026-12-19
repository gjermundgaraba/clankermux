import base64
import hashlib
import unittest

from npm_registry import needs_publish


class RegistryTests(unittest.TestCase):
    def test_only_publish_an_absent_version(self):
        package = {"name": "@scope/example", "version": "1.0.0"}
        registry = {"name": package["name"], "versions": {}}
        self.assertTrue(needs_publish(package, registry, b"tarball", dry_run=False))

        digest = base64.b64encode(hashlib.sha512(b"tarball").digest()).decode()
        registry["versions"]["1.0.0"] = {"dist": {"integrity": f"sha512-{digest}"}}
        self.assertFalse(needs_publish(package, registry, b"tarball", dry_run=False))
        with self.assertRaisesRegex(SystemExit, "different bytes"):
            needs_publish(package, registry, b"changed", dry_run=False)
        self.assertFalse(needs_publish(package, registry, b"changed", dry_run=True))

from hashlib import sha256
from pathlib import Path

rust = Path("cache.rs").read_bytes()
if sha256(rust).hexdigest() != "eefc54c818ace89c738ce0fdc25ec5a658f1d0d2460f1495184f6be15e4c3537":
    raise SystemExit("Review Recent's constructor, post-lock state and writers before updating the digest")

source, _ = rust.decode().split("#[cfg(test)]")
first_method = source.index("    pub fn get")
methods = source[first_method:].removesuffix("}\n\n")
for name in ["get", "insert"]:
    methods = methods.replace(
        f"    pub fn {name}(&self,",
        f"fn {name}<K: Eq, V>(entries: &mut VecDeque<Entry<K, V>>,",
    )
lock = "let mut entries = self.0.lock().unwrap();\n"
methods = methods.replace("        " + lock, "", 1).replace("            " + lock, "", 1)
Path("recent.rs").write_text(source[:first_method] + "}\n\n" + methods)

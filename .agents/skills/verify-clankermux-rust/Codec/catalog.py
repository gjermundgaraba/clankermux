from pathlib import Path
import re

s = Path("proto/catalog.rs").read_text()


def one(pattern):
    found, = re.finditer(pattern, s, re.M | re.S)
    return found[1]


info = one(r"^(pub struct MethodInfo \{.*?^\})")
predicate = one(r"^    pub fn method\(&self, name: &str\) -> Option<&MethodInfo> \{\n        self\.methods\.iter\(\)\.find\(\|m\| (.*?)\)\n    \}")
pick = one(r"^    pub fn describe\(&self, name: &str\) -> Option<Description> \{\n        (let method = self.method\(name\)\?\.clone\(\);)")
used = one(r"        Some\(Description \{\n            protocol: self\.protocol,\n            version: self\.version\.clone\(\),\n            (method),")
pick = pick.replace("self.method(name)?.clone()", "hit?")
Path("named.rs").write_text(f"""
type Class = u64;
type MethodAccess = u64;
type Value = u64;
type ErrorCode = u64;
type Example = u64;
{info}
pub fn predicate(m: &MethodInfo, name: &str) -> bool {{
    {predicate}
}}
pub fn describe(hit: Option<MethodInfo>) -> Option<MethodInfo> {{
    {pick}
    Some({used})
}}
""")

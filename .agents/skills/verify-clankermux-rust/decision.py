from pathlib import Path
import re


def one(pattern, source):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def replace(source, before, after):
    if source.count(before) != 1:
        raise SystemExit(f"Review wait.rs: expected one {before}")
    return source.replace(before, after)


def fields(source, name, names):
    body = one(rf"^pub struct {name} \{{\n(.*?)^}}", source)
    kept = "".join(one(rf"^    pub {field}: [^\n]+,\n", body) for field in names)
    return f"pub struct {name} {{\n{kept}}}\n"


s = Path("session.rs").read_text()
r = Path("records.rs").read_text()
w = Path("wait.rs").read_text()
registry = Path("registry.rs").read_text()

shared = one(r"^pub type Shared = [^\n]+;\n", s)
fail = one(r"^pub type Fail = [^\n]+;\n", registry)

records = (one(r"^use std::collections::BTreeMap;\n", r)
           + one(r"^pub struct Records \{.*?^}\n", r)
           + "impl Records {\n"
           + one(r"^    pub fn tick\(.*?^    }\n", r)
           + one(r"^    fn app\(.*?^    }\n", r)
           + one(r"^    pub fn resolved_since\(.*?^    }\n", r)
           + "}\n")
session = (shared
           + fields(s, "Live", ["stream", "prompts", "last_output"])
           + fields(s, "Parked", ["offset", "marker"])
           + one(r"^pub enum Body \{.*?^}\n", s)
           + fields(s, "Session", ["id", "exited_at", "exit", "wake", "records", "removed", "body"])
           + "impl Session {\n"
           + one(r"^    pub fn live\(.*?^    }\n", s)
           + one(r"^    pub fn cursor\(&self\) -> StreamCursor \{.*?^    }\n", s)
           + "}\n")
validation = one(r"^pub struct Facts \{.*?^pub fn anchor\(.*?^}\n", w)
validation = replace(validation, "new(until: Until)",
                     "new(until: Until, compile: impl FnOnce(&str) -> Result<Regex, regex::Error>)")
validation = replace(validation, "Regex::new(&regex)", "compile(&regex)")
decision = one(r"^pub struct Waiter \{.*?^fn at\(.*?^}\n", w)
suffix = one(r"^    fn fallback\(.*?(^        let ended = .*?)(?=^    }\n}\n)", decision)
decision = replace(decision, suffix, "        (|| {\n" + suffix + "        })()\n")

with Path("plain.rs").open("a") as out:
    out.write("""
pub(crate) mod decision {
use super::{Plain, Needle};
use crate::stream::Stream;
use std::{collections::VecDeque, sync::{Arc, Mutex}};
use tokio::sync::Notify;
use proto::{Exit, StatusRecord};
""")
    out.write(fail + one(r"\Ause std::time::Duration;.*?^use tokio::time::Instant;\n", w))
    out.write(records + session + validation + decision)
    out.write('#[cfg(verify_wait)]\ninclude!("verify-wait.rs");\n}\n')

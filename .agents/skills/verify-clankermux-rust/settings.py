from hashlib import sha256
from pathlib import Path
import re

cli = Path("cli-main.rs").read_bytes().decode()
server = Path("server-lib.rs").read_bytes().decode()
registry = Path("registry.rs").read_bytes().decode()


def one(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def replace(source, old, new):
    if source.count(old) != 1:
        raise SystemExit("Review CLI size projection: " + old)
    return source.replace(old, new)


serve = one(cli, r"^async fn serve\(.*?^}\n")
entry = one(cli, r"^async fn main\(\).*?^}\n")
command = one(cli, r"^#\[derive\(Parser\)\]\n.*?^    Serve\(ServeArgs\),\n")
options = one(cli, r"^#\[derive\(Args\)\]\nstruct ServeArgs \{.*?^}\n")
dispatch = one(cli, r"^async fn run\(.*?^    if let Some\(Command::Serve.*?^    }\n")
defaults = one(server, r"^pub fn default_config\(.*?^}\n")
store = one(registry, r"^    pub fn new\(config: Config\).*?^    }\n")
constant = one(cli, r"^const MAX_JSON_INTEGER: u64 = .*?;\n")
size = one(cli, r"^fn parse_byte_size\(.*?^}\n")
ring = one(cli, r"^fn parse_ring_size\(.*?^}\n")
base = one(defaults, r"^        limits: .*?,\n")
changes = one(serve, r"^    config\.limits\..*?(?=^    if let Some\(park\))")
units = one(size, r"^    let scale: u64 = match .*?^    };\n")
checks = one(size, r"^    let bytes = value\..*?^}\n")
initial = one(defaults, r"^        version: .*?,\n")
release = one(serve, r"^    config\.version = .*?;\n")
suffix = one(units, r"let scale: u64 = match (.*?) \{")
context = [
    entry, command, options, dispatch, store,
    replace(defaults, base, ""), replace(serve, changes, ""), replace(size, units, suffix),
]
digest = sha256("\0".join(context).encode()).hexdigest()
if digest != "ed43bf0cdfb0061359e80ee0e55b27fdbe41120130b87ca7483b163473c3892c":
    raise SystemExit("Review CLI binding, size parser scope and registry setup: " + digest)

package = 'env!("CARGO_PKG_VERSION").into()'
initial = replace(initial, package, "server_version")
release = replace(release, package, "cli_version")
prefix = replace(size, units + checks, "")
units = replace(units, suffix, "unit")
if not re.fullmatch(
    r'    let scale: u64 = match unit \{\n'
    r'(?:        "[a-z]*"(?: \| "[a-z]*")* => [0-9]+(?: \* [0-9]+)*,\n)+'
    r'        _ => return Err\(invalid\(\)\),\n    \};\n',
    units,
):
    raise SystemExit("Review control flow before extracting the size multiplier")
prefix = replace(prefix, "spec\n        .find(", "find(spec, ")
prefix = replace(prefix, '"not a byte size: 4MiB, 16M, 4194304".to_string()', "()")
prefix = replace(prefix, "Result<u64, String>", "Result<u64, ()>")
checks = replace(checks, 'format!("byte size {spec:?} is too large")', "()")
ring = replace(ring, "Result<u64, String>", "Result<u64, ()>")
ring = replace(ring, '"ring size must be at least 1 byte".into()', "()")

with Path("gate.rs").open("a") as gate:
    gate.write(constant + """
fn find<F: FnMut(char) -> bool>(_s: &str, _f: F) -> Option<usize> { unreachable!() }

fn multiplier(unit: &str) -> Result<u64, ()> {
    let invalid = || ();
""" + units + """    Ok(scale)
}

fn checked_size(value: u64, unit: &str) -> Result<u64, ()> {
    let invalid = || ();
    let scale = multiplier(unit)?;
""" + checks + prefix + f"""    checked_size(value, {suffix})
}}
""" + ring + """
fn defaults(server_version: String) -> Config {
    Config {
""" + base + initial + """    }
}

fn configure(mut config: Config, cli_version: String, ring: Option<u64>, scrollback: Option<u64>,
    remove_grace_ms: Option<u64>) -> Config {
""" + changes + release + """    config
}
""")

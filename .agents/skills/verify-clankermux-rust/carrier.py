from hashlib import sha256
from pathlib import Path
import re

ws = Path("ws.rs").read_text()
lib = Path("server-lib.rs").read_text()
connection = Path("server-connection.rs").read_text()


def one(source, pattern):
    span, = re.findall(pattern, source, re.M | re.S)
    return span


cli = Path("cli-main.rs").read_text()
sections = [
    ws.split("#[cfg(test)]")[0],
    one(lib, r"^pub fn bind_unix\(.*?^pub fn socket_path\(.*?^}\n"),
    one(connection, r"^pub async fn serve_connection<.*?^}\n"),
    one(cli, r"^async fn serve\(.*?^async fn bind_ws\(.*?^}\n"),
    one(cli, r"^const SOCKET_ENV: &str = .*?;\n"),
    one(cli, r"^struct ServeArgs \{.*?^}\n"),
    one(cli, r"^fn parse_ws_bind\(.*?^async fn relay\(.*?^}\n"),
    one(cli, r"^    let command = match \(cli.stdio, cli.command\).*?^    let target = Target \{"),
]
digest = sha256("\0".join(sections).encode()).hexdigest()
if digest != "6c16c85184390ef6d49bc1e9a8144ff784a56b3ea811fd41810387f2fb3178fd":
    raise SystemExit("Review socket modes and paths, relay, TLS, origin, proxy and WebSocket dispatch: " + digest)

proxy = one(ws, r"^fn proxy_access\(.*?\n(.*?)^}")
proxy = proxy[proxy.index("    let value = "):]
proxy = proxy.replace("values.next().ok_or(None)?.to_str().map_err(|_| None)?", "first.ok_or(())??")
proxy = proxy.replace("Err(None)", "Err(())")
proxy = proxy.replace("values.next()", "second")
proxy = proxy.replace("value.split_once(':')", "split")
proxy = proxy.replace("uuid::Uuid::try_parse(id).map_err(|_| None)?", "parsed?")
proxy = proxy.replace("uuid.to_string()", "uuid")
proxy = proxy.replace("id.to_owned()", "id.into()")
prefix, modes = proxy.split("    match mode {")
proxy = prefix+"    by_mode(mode, session)\n"
unix = one(lib, r"^        match stream.peer_cred\(\) \{(.*?)^        \}")
unix = unix.replace("cred.uid()", "cred")
raw = one(connection, r"^    serve_with_access\(reader, writer, registry, accepted, (Access::\w+)\).await;")
unix = re.sub(r"registry.connections.spawn\(connection::serve_connection\(.*?\)\);", f"Some({raw})", unix, flags=re.S)
unix = unix.replace("drop(stream)", "None")
listen = one(ws, r"^    (if !listener.local_addr\(\)\?\.ip\(\).is_loopback\(\) \{.*?^    \})")
listen = listen.replace("listener.local_addr()?.ip().is_loopback()", "loopback")
listen = re.sub(r'return Err\(invalid\("[^"]*"\)\);', "return false;", listen)
default = one(ws, r"^    let default = (match scheme.as_str\(\) \{.*?^    \});")
default = default.replace("scheme.as_str()", "scheme")
deadline, deadline2 = re.findall(r"^    let timeout = (Duration::from_millis\(limits.hello_timeout\));$", ws, re.M)
assert deadline == deadline2
auth = one(ws, r"^                    (request\n\s+\.headers\(\).*?\.ok_or\(Some\(\"origin not allowed\"\)\))")
auth = re.sub(r"request\n.*?\.filter", "origin.filter", auth, flags=re.S).replace("origins.contains(o)", "listed")
auth = auth.replace("|o|", "|_|")

code = f"""
fn unix(uid:u32, observation:Result<u32,()>) -> Option<Access> {{
    match observation {{{unix}    }}
}}
fn listen(loopback:bool) -> bool {{
    {listen}
    true
}}
fn proxy<'a>(first:Option<Result<&'a str,()>>,second:Option<()>,
             split:Option<(&'a str,&'a str)>,parsed:Result<String,()>)
             -> Result<Access,()> {{
{proxy}}}
fn by_mode(mode:&str,session:Option<String>) -> Result<Access,()> {{
    match mode {{{modes}}}
fn origin(origin:Option<String>,listed:bool) -> Result<Access,Option<&'static str>> {{
    {auth}
}}
fn default_port(scheme:&str) -> Option<u16> {{
    {default}
}}
fn upgrade_timeout(limits:&Limits) -> Duration {{
    {deadline}
}}
"""
bind = one(cli,r"^fn parse_ws_bind.*?\n(.*?)^}")
bind = bind.replace("bind.parse::<SocketAddr>()", "addr")
bind = bind.replace("addr.ip().is_loopback()", "addr.1")
bind = re.sub(r'Err\("not a port .*?".into\(\)\)', "Err(())", bind)
needs = one(cli,r"^    let needs_tailnet = (.*?);$")
target = one(cli,r"^    let ip = status.*?        \.find\(\|ip\| ip\.is_ipv4\(\)\)\n(        \.or\([^\n]+\))")
target = target.replace("status.this.tailscale_ips.first()", "first").strip()
ceiling = one(ws, r"^fn message_ceiling\(.*?\n(.*?)^}")
duration = one(ws,r"^            if let Ok\(Ok\(\(ws, access\)\)\) =\n                tokio::time::timeout_at\(([^,]+), handshake\).await")
timing = one(ws,r"^            match tokio::time::timeout_at\(([^,]+), handshake\).await")
assert duration == timing == "accepted + timeout"

code += f"""
use proto::HEADER_LEN;
enum WsBind {{ Port(u16), Loopback((u64,bool)) }}

fn parse_ws_bind(bind:&str, addr:Result<(u64,bool),()>) -> Result<WsBind,()> {{
{bind}}}

fn needs_tailnet(tcp:Option<u16>,ws_bind:Option<WsBind>,tls_files:Option<()>) -> bool {{
    {needs}
}}

fn address(v4:Option<u64>,first:Option<u64>) -> Option<u64> {{
    v4{target}
}}

fn message_ceiling(max_frame:u64) -> usize {{
{ceiling}}}
"""
body = one(ws, r"^pub fn origin\(.*?\n(.*?)^}")
prefix = body[:body.index("    let bad = ")]
prefix = prefix.replace("Ok(text.into())", "Ok(Origin::Null)")
guard = one(ws, r"^    (if scheme\.is_empty\(\).*?^    \})")
legal = """!scheme
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"+-.".contains(&b))"""
assert guard.count(legal) == 1
guard = guard.replace(legal, "!legal_scheme")
guard = guard.replace("rest.contains(['/', '?', '#', '@'])", "bad_rest")
guard = guard.replace("scheme.is_empty()", "empty_scheme").replace("rest.is_empty()", "empty_rest")
guard = guard.replace("Err(bad())", "Err(())")
host = one(ws, r"^    (let \(host, port\) = match rest\.rsplit_once.*?^    \};)")
host = host.replace("rest.rsplit_once(':')","right")
host = host.replace("!rest.ends_with(']')","!bracket")
host = host.replace("map_err(|_| bad())", "map_err(|_| ())")
ret = body[body.index("    Ok(match port {"):]
ret = ret.replace('format!("{scheme}://{host}:{port}")', "Origin::Named(lower_scheme,host,Some(port))")
ret = ret.replace('format!("{scheme}://{host}")', "Origin::Named(lower_scheme,host,None)")
successful = one(ws,r"^            (if let Ok\(Ok\(\(ws, access\)\)\) =.*?^            \})")
successful = successful.replace("tokio::time::timeout_at(accepted + timeout, handshake).await","outcome")
successful = successful.replace("serve_socket(ws, registry, accepted, access).await;", "return Some((ws, accepted, access));")
browser = one(ws,r"^            (match tokio::time::timeout_at.*?^            \})")
browser = browser.replace("tokio::time::timeout_at(accepted + timeout, handshake).await","outcome")
browser = browser.replace("serve_socket(ws, registry, accepted, access).await", "Some((ws, accepted, access))")
browser = re.sub(r"tracing::debug!.*?\),", "None,", browser).replace("Err(error)", "Err(_)")
code += f"""
enum Origin<'a> {{ Null, Named(&'a str, &'a str, Option<u16>) }}

fn normalized<'a>(text:&'a str, empty_scheme:bool, legal_scheme:bool, empty_rest:bool,
                  bad_rest:bool, lower_scheme:&'a str, rest:&'a str, bracket:bool,
                  right:Option<(&'a str,&'a str)>) -> Result<Origin<'a>,()> {{
{prefix}
    {guard}
    {host}
    let default = default_port(lower_scheme);
{ret}
}}

fn proxy_ready<S,T>(outcome:Result<Result<(S, Access),()>,()>,accepted:T) -> Option<(S,T,Access)> {{
    {successful}
    None
}}

fn browser_ready<S,T>(outcome:Result<Result<(S, Access),()>,()>,accepted:T) -> Option<(S,T,Access)> {{
    {browser}
}}
"""
check = one(ws, r"^    let check = .*?\n(.*?)^    \};")
check = check.replace("authorize(request)", "authorization")
check = check.replace("body.map(str::to_owned)", "body")
check = check.replace("granted = Some(access);", "*granted = Some(access);")
finish = one(ws, r"^    (let access = granted\.expect.*?Ok\(\(ws, access\)\))$")
direct = one(connection, r"^    serve_with_access\(reader, writer, registry, (accepted, Access::\w+)\)\.await;")
socket = one(ws, r"^    serve_with_access\(reader, writer, registry, (accepted, access)\)\.await;")
tcp = one(lib, r"^        (connection::serve_connection\(stream, registry\.clone\(\), accepted\))$")
tcp = tcp.replace("connection::serve_connection(stream, registry.clone(), ", "stream_access(")

code += f"""
enum StatusCode {{ DEFAULT, FORBIDDEN }}
struct ErrorResponse {{ status: StatusCode, body: Option<String> }}

impl ErrorResponse {{
    fn new(body: Option<String>) -> Self {{
        Self {{body, status: StatusCode::DEFAULT}}
    }}
    fn status_mut(&mut self) -> &mut StatusCode {{
        &mut self.status
    }}
}}

fn callback<R>(authorization: Result<Access, Option<String>>, response: R,
               granted: &mut Option<Access>) -> Result<R, ErrorResponse> {{
{check}
}}

fn finish_upgrade<S>(granted: Option<Access>, ws: S) -> Result<(S, Access), ()> {{
    {finish}
}}

fn stream_access<T>(accepted:T) -> (T, Access) {{ ({direct}) }}
fn socket_access<T>(accepted:T, access: Access) -> (T, Access) {{ ({socket}) }}
fn tcp_access<T>(accepted:T) -> (T, Access) {{ {tcp} }}
"""

feed = one(ws, r"^            match message\.map_err\(other\)\? \{\n(.*?)^            \}")
feed = feed.replace("let (header, _) = parse_frame(&bytes, max_frame).map_err(invalid)?;",
                    "let header = match parsed { Ok(h) => h, Err(()) => return Feed::Invalid };")
feed = feed.replace("Ok(Some((header, bytes.slice(HEADER_LEN..))))", "Feed::Frame(header, &bytes[HEADER_LEN..])")
feed = feed.replace("=> {}", "=> Feed::Ignore,").replace("=> break,", "=> Feed::End,")
feed = feed.replace('return Err(invalid("frames travel as binary messages"))', "Feed::Invalid")
binary = one(ws, r"^        self\.send\((Message::Binary\(frame\.into\(\)\))\)$").replace("frame.into()", "frame")
other = one(ws, r"^    match error \{\n(.*?)^    \}")
other = other.replace("invalid(e)", "true").replace("e => io::Error::other(e)", "_ => false").replace("Capacity(e)", "Capacity(_)")
other = other.replace("Error::", "SocketFailure::")
code += f"""
enum Message<B> {{ Binary(B), Ping(()), Pong(()), Close(()), Text, Frame }}
enum Feed<'a> {{ Frame(Header, &'a [u8]), Ignore, End, Invalid }}
enum SocketFailure {{ Io(bool), Capacity(()), Other }}

fn inbound<'a>(message: Message<&'a [u8]>, parsed: Result<Header, ()>) -> Feed<'a> {{
    match message {{
{feed}    }}
}}
fn outbound<B>(frame: B) -> Message<B> {{ {binary} }}
fn other(error: SocketFailure) -> bool {{
    match error {{
{other}    }}
}}
"""

path = one(lib, r"^pub fn socket_path\(.*?\n(.*?)^}")
path = path.replace('std::env::var_os("XDG_RUNTIME_DIR")', "runtime")
path = path.replace("v.is_empty()", "v.1")
path = path.replace("PathBuf::from(dir).join(", "(Some(dir.0), ")
path = path.replace("state_dir().join(", "(None, ")
create = one(lib, r"^    (if let Some\(dir\) = socket\.parent.*?^    \})")
create = create.replace("socket.parent()", "parent").replace("!d.as_os_str().is_empty()", "!d.1")
create = re.sub(r"std::fs::DirBuilder.*?\.mode\(([^)]+)\).*?\.create\(dir\)\?;", r"return Some((dir.0, \1));", create, flags=re.S)
mode = one(lib, r"^    std::fs::set_permissions\(socket, PermissionsExt::from_mode\(([^)]+)\)\)\?;")
files = one(cli, r"^    let tls_files = (match \(tls_cert, tls_key\).*?^    \});")
files = files.replace("server::tls::Source::Files { cert, key }", "(cert, key)")
proxy_bind = one(cli, r"^    (if let Some\(port\) = proxy_port \{.*?^        let listener = tokio::net::TcpListener::bind\(.*?\)\.await\?;)")
proxy_bind = re.sub(r"let listener = tokio::net::TcpListener::bind\(\((.*?), (.*?)\)\)\.await\?;",
                    r"return Some((const { \1.octets() }, \2));", proxy_bind)
constructor = one(cli, r"^    (Ok\(SocketAddr::new\(.*?\)\))$")
constructor = constructor.replace("SocketAddr::new", "ListenerTarget::Tailnet").replace("*ip", "ip")
tcp_listener = one(cli, r"^    (let mut tcp_listener = None;.*?^    \})")
tcp_listener = tcp_listener.replace("tailnet.as_ref()", "tailnet")
tcp_listener = re.sub(r"tokio::net::TcpListener::bind\((.*?)\)\.await\?", r"\1", tcp_listener)
listener = one(cli, r"^    (let addr = match bind .*?^    };)")
listener = listener.replace("=> addr,", "=> ListenerTarget::Loopback(addr),")
bound = one(cli, r"^    let listener = tokio::net::TcpListener::bind\((.*?)\)\.await\?;$")
source = one(cli, r"^    (let source = if let Some\(files\) = tls_files .*?^    };)")
source = source.replace("        files", "        Cert::Files(files)")
source = re.sub(r"let \(api, status\).*?domain,\n        \}", "Cert::Tailnet(domain?)", source, flags=re.S)
relay = one(cli, r"^async fn relay\(.*?^    let mut stdout.*?\n(.*?)^}")
relay = relay.replace("tokio::io::copy(&mut from_server, &mut stdout).await?", "forward?").replace("stdout.flush().await?", "flush?")
code += f"""
fn socket_path(runtime: Option<(u64, bool)>) -> (Option<u64>, &'static str) {{
{path}}}

fn parent_mode(parent: Option<(u64, bool)>) -> Option<(u64, u32)> {{
    {create}
    None
}}
fn socket_mode() -> u32 {{ {mode} }}

enum ListenerTarget {{ Tailnet(u64,u16), Loopback((u64,bool)) }}
enum Cert {{ Files((u64,u64)), Tailnet(u64) }}

fn proxy_target(proxy_port:Option<u16>) -> Option<([u8;4],u16)> {{
    {proxy_bind}
    }}
    None
}}

fn tailnet_addr(tailnet:Result<u64,()>, port:u16) -> Result<ListenerTarget,()> {{
    let ip = tailnet?;
    {constructor}
}}
fn tcp_target(tcp:Option<u16>, tailnet:Result<u64,()>) -> Result<Option<ListenerTarget>,()> {{
    {tcp_listener}
    Ok(tcp_listener)
}}

fn tls_files(tls_cert:Option<u64>, tls_key:Option<u64>) -> Option<(u64,u64)> {{
    {files}
}}
fn tls_listener(bind:WsBind, tailnet:Result<u64,()>, tls_files:Option<(u64,u64)>, domain:Result<u64,()>) ->
    Result<(ListenerTarget,Cert),()> {{
    {listener}
    {source}
    Ok(({bound}, source))
}}
fn relay_result(forward: Result<(),()>, flush: Result<(),()>) -> Result<i32,()> {{
{relay}}}
"""

args = one(cli, r"^    (let command = match \(cli\.stdio, cli\.command\).*?^    };)")
args = args.replace("cli.stdio", "stdio").replace("cli.command", "command")
args = re.sub(r"Err\(Fail::Usage\([^\n]+\)\)", "Err(())", args)
args = args.replace("            emit(LICENSES);\n            return Ok(0);", "            return Ok(None);")
socket = one(cli, r"^    (let socket = cli\n.*?^    let Some\(command\).*?^    };)")
socket = socket.replace("cli\n        .socket", "explicit").replace("std::env::var_os(SOCKET_ENV)", "selected")
socket = socket.replace("!v.is_empty()", "!v.1").replace(".map(PathBuf::from)", ".map(|v| v.0)")
socket = socket.replace("unwrap_or_else(server::socket_path)", "unwrap_or(default)")
socket = socket.replace("let Some(command)", "let Some(_)").replace("return relay(socket).await;", "return Ok(Some(socket));")
socket = socket.replace("or_else(|| {", "or({")
code += f"""
enum Command {{ Licenses, Other }}
fn relayed(stdio: bool, command: Option<Command>, explicit: Option<u64>,
           selected: Option<(u64, bool)>, default: u64) -> Result<Option<u64>,()> {{
    {args}
    {socket}
    Ok(None)
}}
"""


Path("gate.rs").write_text(Path("gate.rs").read_text()+code)

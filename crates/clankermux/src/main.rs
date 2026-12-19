mod attach;

use std::fmt::Write as _;
use std::io::Read as _;
use std::net::SocketAddr;
use std::path::PathBuf;

use base64::Engine as _;
use clap::{Args, Parser, Subcommand};
use client::connection::hello;
use client::{Connection, Endpoint, Error};
use proto::catalog::{Catalog, DescribeParams, Description};
use proto::{
    AckParams, Acked, CancelParams, CreateParams, CursorParams, DetachParams, LabelParams,
    ListParams, OnExit, OutputMatch, Page, ProgramState, Read, ReadFormat, ReadParams, ReadScope,
    ResizeParams, SendParams, SendWait, Sent, Session, SessionParams, SignalParams, SizePolicy,
    StatusMatch, SubscribeParams, Subscribed, Tail, TailParams, Until, WaitParams, WaitReason,
    Waited,
};
use serde::Serialize;
use serde::de::DeserializeOwned;

const DETACH_KEY: &str = "C-\\";

const SESSION_ENV: &str = "CLANKERMUX_SESSION";
const SOCKET_ENV: &str = "CLANKERMUX_SOCKET";

const EXIT_USAGE: i32 = 2;
const EXIT_TARGET: i32 = 3;
const EXIT_UNREACHABLE: i32 = 4;
const EXIT_TIMEOUT: i32 = 124;
const EXIT_INTERRUPTED: i32 = 130;

#[derive(Parser)]
#[command(version, about = "clankermux terminal multiplexer")]
struct Cli {
    /// Unix socket path; `$CLANKERMUX_SOCKET` by default, except for
    /// `serve`.
    #[arg(long, global = true)]
    socket: Option<PathBuf>,
    /// Connect over TCP to `HOST:PORT` on the tailnet.
    #[arg(long, global = true, value_name = "HOST:PORT", conflicts_with_all = ["socket", "ssh"])]
    connect: Option<String>,
    /// Connect through `ssh DESTINATION clankermux --stdio`.
    #[arg(
        long,
        global = true,
        value_name = "DESTINATION",
        conflicts_with = "socket"
    )]
    ssh: Option<String>,
    /// Print replies as JSON.
    #[arg(long, global = true)]
    json: bool,
    /// Session id, label, or at least four characters from either end of the id.
    /// Defaults to `$CLANKERMUX_SESSION` on the socket named by `$CLANKERMUX_SOCKET`.
    #[arg(short, long, global = true, value_parser = clap::builder::NonEmptyStringValueParser::new())]
    session: Option<String>,
    /// Relay between stdio and the Unix socket, for `ssh`.
    #[arg(long, conflicts_with_all = ["connect", "ssh", "json"])]
    stdio: bool,
    /// Print the guide for agents, as `skill show` does.
    #[arg(long, conflicts_with = "stdio")]
    skill: bool,
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Run the server.
    Serve(ServeArgs),
    /// Start a session; `argv` after `--`, the login shell by default.
    Create(CreateArgs),
    /// List sessions.
    List,
    /// Show one session with its program status.
    Inspect,
    /// Attach the terminal to a session.
    Attach {
        #[arg(long)]
        read_only: bool,
        /// Press the prefix then `d` to detach, or twice to send the prefix.
        #[arg(long, default_value = DETACH_KEY, value_parser = parse_detach_key)]
        detach_key: u8,
    },
    /// Hang up the session's process group.
    End,
    /// Send a signal by name (`TERM`, `INT`, `KILL`, ...).
    Signal { signal: String },
    /// Delete an exited session.
    Remove,
    /// Set the label.
    Label { label: String },
    /// Set the size (`COLSxROWS`, or `COLSx` or `xROWS` to keep the
    /// other), the size policy, or both.
    #[command(group(
        clap::ArgGroup::new("change")
            .args(["size", "policy"])
            .multiple(true)
            .required(true)
    ))]
    Resize {
        #[arg(value_name = "SIZE", value_parser = parse_size)]
        size: Option<Sides>,
        /// `latest`: the most recent viewport report wins; `smallest`: the
        /// smallest viewport among the attachments; `fixed`: only resize
        /// changes the size.
        #[arg(long, value_parser = wire::<SizePolicy>)]
        policy: Option<SizePolicy>,
    },
    /// Close another client's attachment; `inspect` lists them by channel.
    Detach {
        channel: u64,
        /// Told to the detached client.
        #[arg(long)]
        reason: Option<String>,
    },
    /// Print the screen, with history lines before it, or another scope.
    Read {
        /// History lines before the screen, for scope `screen`.
        #[arg(long)]
        scrollback: Option<u32>,
        /// `text`, `vt` (with control sequences) or `html`.
        #[arg(long, value_parser = wire::<ReadFormat>)]
        format: Option<ReadFormat>,
        /// `screen`, `history` (all of it, then the screen), `alternate`
        /// or `last_command` (its output, from shell integration).
        #[arg(long, value_parser = wire::<ReadScope>)]
        scope: Option<ReadScope>,
    },
    /// Print the output stream as plain text, from a stream offset.
    Tail {
        /// The stream offset to start at; by default the oldest byte kept.
        #[arg(long)]
        after: Option<u64>,
        /// Keep printing what follows until the session's stream ends.
        #[arg(long)]
        follow: bool,
    },
    /// Send text as typed, named keys, or stdin's bytes; optionally wait
    /// for what follows.
    #[command(group(
        clap::ArgGroup::new("payload")
            .args(["text", "enter", "keys", "bytes"])
            .multiple(true)
            .required(true)
    ))]
    Send(SendArgs),
    /// Wait for the session to exit, print a match, show a status or a
    /// prompt, or fall quiet.
    #[command(mut_group("conditions", |group| group.required(true)))]
    Wait {
        #[command(flatten)]
        wait: WaitArgs,
    },
    /// Mark the session's `done` and `error` records seen: those named,
    /// or all of them.
    Ack {
        /// The records; all of the session's when left out.
        #[arg(value_name = "ID")]
        ids: Vec<String>,
    },
    /// Print the sessions, then their events as JSON lines, each with its
    /// `seq`, until interrupted.
    Events {
        /// Start after this event, replaying the ones the server kept;
        /// when it kept too few the sessions are printed first, as without.
        #[arg(long, value_name = "SEQ")]
        after: Option<u64>,
        /// The server incarnation `--after` counts in, as `events` prints
        /// it on stderr; the connected server's by default.
        #[arg(long, value_name = "ID", requires = "after")]
        incarnation: Option<String>,
    },
    /// Print the license and third-party notices without contacting a server.
    Licenses,
    /// The guide for agents.
    Skill {
        #[command(subcommand)]
        command: SkillCommand,
    },
    /// The protocol itself: the server's methods, and requests as they
    /// are.
    Api {
        #[command(subcommand)]
        command: ApiCommand,
    },
}

#[derive(Subcommand)]
enum ApiCommand {
    /// The server's methods, their class, minimum access and summary.
    List,
    /// One method: its params, result, errors and examples.
    Describe { method: String },
    /// Send one request as it is and print its result; no session is
    /// assumed.
    Call {
        method: String,
        /// The params as JSON, `-` for stdin.
        #[arg(default_value = "{}", value_parser = parse_api_params)]
        params: serde_json::Value,
    },
}

#[derive(Args)]
struct WaitArgs {
    #[command(flatten)]
    conditions: Conditions,
    /// Give up after DUR (`500ms`, `10s`, `2m`, or seconds) and exit 124.
    #[arg(long, value_name = "DUR", value_parser = parse_duration, requires = "conditions")]
    timeout: Option<u64>,
}

#[derive(Args)]
#[group(id = "conditions", multiple = true)]
struct Conditions {
    /// Until the session exits; then exit with its status (128 + the
    /// signal's number for a signal).
    #[arg(long = "wait-exit", visible_alias = "exit")]
    exit: bool,
    /// Until its output, escape sequences aside, matches RE (Rust regex).
    #[arg(long = "wait-match", visible_alias = "match", value_name = "RE")]
    matching: Option<String>,
    /// Until a program status record is in one of these states (`idle`,
    /// `working`, `done`, `blocked`, `error`).
    #[arg(
        long = "wait-status",
        visible_alias = "status",
        value_name = "STATE,...",
        value_delimiter = ','
    )]
    status: Vec<ProgramState>,
    /// Until the terminal reports a primary shell prompt.
    #[arg(long = "wait-prompt", visible_alias = "prompt")]
    prompt: bool,
    /// Until no output for MS milliseconds.
    #[arg(long = "wait-quiet", visible_alias = "quiet", value_name = "MS")]
    quiet: Option<u64>,
}

impl Conditions {
    fn until(&self) -> Until {
        Until {
            exited: self.exit.then_some(true),
            output: self.matching.clone().map(|regex| OutputMatch {
                text: None,
                regex: Some(regex),
            }),
            status: (!self.status.is_empty()).then(|| StatusMatch {
                states: self.status.clone(),
                record: None,
            }),
            prompt: self.prompt.then_some(true),
            quiet_ms: self.quiet,
        }
    }
}

fn parse_duration(spec: &str) -> Result<u64, String> {
    let invalid = || "not a duration: 500ms, 10s, 2m, 1h".to_string();
    let (number, unit) = match spec.find(|c: char| !c.is_ascii_digit() && c != '.') {
        Some(at) => spec.split_at(at),
        None => (spec, "s"),
    };
    let scale = match unit {
        "ms" => 0.001,
        "s" => 1.0,
        "m" => 60.0,
        "h" => 3600.0,
        _ => return Err(invalid()),
    };
    number
        .parse::<f64>()
        .ok()
        .and_then(|n| std::time::Duration::try_from_secs_f64(n * scale).ok())
        .and_then(|d| u64::try_from(d.as_millis()).ok())
        .ok_or_else(invalid)
}

#[derive(Subcommand)]
enum SkillCommand {
    /// Print it: what a session is, the commands, the exit codes, the
    /// rules.
    Show,
}

const SKILL: &str = include_str!("skill.md");
static LICENSES: &str = concat!(
    include_str!("../../../LICENSE"),
    "\n",
    include_str!("../../../licenses/engine.txt"),
    "\n",
    include_str!("../../../licenses/native.txt")
);

fn parse_api_params(params: &str) -> Result<serde_json::Value, String> {
    let mut stdin = String::new();
    let text = if params == "-" {
        std::io::stdin()
            .read_to_string(&mut stdin)
            .map_err(|e| format!("cannot read stdin: {e}"))?;
        &stdin
    } else {
        params
    };
    serde_json::from_str(text).map_err(|e| format!("not JSON: {e}"))
}

enum Fail {
    Client(Error),
    Usage(String),
    Target(String),
    Unreachable(String),
    Interrupted,
}

impl From<Error> for Fail {
    fn from(e: Error) -> Self {
        Fail::Client(e)
    }
}

impl From<std::io::Error> for Fail {
    fn from(e: std::io::Error) -> Self {
        Fail::Client(e.into())
    }
}

fn parse_detach_key(spec: &str) -> Result<u8, String> {
    attach::parse_key(spec).ok_or_else(|| "use C-<letter> or C-<@ [ \\ ] ^ _ ?>".into())
}

fn parse_env(entry: &str) -> Result<(String, String), String> {
    entry
        .split_once('=')
        .filter(|(name, _)| !name.is_empty())
        .map(|(name, value)| (name.to_string(), value.to_string()))
        .ok_or_else(|| "not NAME=value".into())
}

fn parse_key_name(name: &str) -> Result<String, String> {
    match ghostty_vt::keys::KeyPress::parse(name) {
        Some(_) => Ok(name.to_string()),
        None => Err("not a key name".into()),
    }
}

fn wire<T: DeserializeOwned>(name: &str) -> Result<T, String> {
    serde_json::from_value(serde_json::Value::String(name.into())).map_err(|e| e.to_string())
}

async fn connect(endpoint: &Endpoint) -> Result<Connection, Error> {
    endpoint
        .connect(hello("clankermux", Some(ghostty_vt::ENGINE)))
        .await
}

async fn all_sessions(conn: &Connection) -> Result<Vec<Session>, Error> {
    let first = conn.call("list", ListParams::default()).await?;
    following_pages(conn, first).await
}

async fn following_pages(conn: &Connection, mut page: Page) -> Result<Vec<Session>, Error> {
    let mut sessions = Vec::new();
    loop {
        sessions.extend(page.sessions);
        let Some(after) = page.next else {
            return Ok(sessions);
        };
        page = conn.call("list", ListParams { after: Some(after) }).await?;
    }
}

fn matching<'a>(sessions: &'a [Session], needle: &str) -> Vec<&'a Session> {
    let label = needle.to_lowercase();
    let rules: [&dyn Fn(&Session) -> bool; 3] = [
        &|s| s.id == needle,
        &|s| s.label.to_lowercase() == label,
        &|s| needle.chars().count() >= 4 && (s.id.starts_with(needle) || s.id.ends_with(needle)),
    ];
    rules
        .iter()
        .map(|rule| sessions.iter().filter(|s| rule(s)).collect::<Vec<_>>())
        .find(|found| !found.is_empty())
        .unwrap_or_default()
}

struct Target {
    session: Option<String>,
    here: bool,
}

async fn resolve(conn: &Connection, target: &Target) -> Result<Session, Fail> {
    let inside = std::env::var(SESSION_ENV).ok().filter(|v| !v.is_empty());
    let needle = match (target.session.clone(), inside) {
        (Some(needle), _) => needle,
        (None, Some(inside)) if target.here => inside,
        (None, Some(_)) => {
            return Err(Fail::Usage(format!(
                "a session is needed: ${SESSION_ENV} is a session of the server in \
                 ${SOCKET_ENV}, not of this one"
            )));
        }
        (None, None) => {
            return Err(Fail::Usage(format!(
                "a session is needed: name one, or run inside a session (${SESSION_ENV})"
            )));
        }
    };
    let exact = SessionParams {
        session: needle.clone(),
    };
    match conn.call("inspect", exact).await {
        Ok(session) => return Ok(session),
        Err(Error::Server(e)) if e.code == proto::ErrorCode::NoSuchSession => {}
        Err(err) => return Err(err.into()),
    }
    let sessions = all_sessions(conn).await?;
    let found = matching(&sessions, &needle);
    let (what, candidates) = match found.as_slice() {
        [s] => return Ok((*s).clone()),
        [] => ("no session matches", sessions.iter().collect()),
        _ => ("several sessions match", found),
    };
    let mut message = format!("{what} {needle:?}");
    for s in candidates {
        let _ = write!(
            message,
            "\n  {}  {}  {}",
            short_id(&s.id),
            s.label,
            s.status
        );
    }
    Err(Fail::Target(message))
}

fn short_id(id: &str) -> &str {
    id.get(id.len().saturating_sub(6)..).unwrap_or(id)
}

type Sides = (Option<u16>, Option<u16>);

fn parse_size(spec: &str) -> Result<Sides, String> {
    let bad = || "not COLSxROWS, COLSx or xROWS".to_string();
    let (cols, rows) = spec.split_once('x').ok_or_else(bad)?;
    let side = |s: &str| {
        (!s.is_empty())
            .then(|| s.parse::<u16>().map_err(|_| bad()))
            .transpose()
    };
    match (side(cols)?, side(rows)?) {
        (None, None) => Err(bad()),
        sides => Ok(sides),
    }
}

fn emit(text: &str) {
    use std::io::Write as _;
    let mut out = std::io::stdout().lock();
    if let Err(err) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        if err.kind() == std::io::ErrorKind::BrokenPipe {
            std::process::exit(0);
        }
        eprintln!("clankermux: {err}");
        std::process::exit(1);
    }
}

fn emit_json<T: Serialize>(value: &T) {
    emit(&format!(
        "{}\n",
        serde_json::to_string_pretty(value).unwrap()
    ));
}

fn print<T: Serialize>(json: bool, value: &T, human: impl FnOnce(&T)) {
    if json {
        emit_json(value);
    } else {
        human(value);
    }
}

fn session_line(s: &Session) {
    let exit = match &s.exit {
        Some(proto::Exit::Code { code }) => format!(" exit {code}"),
        Some(proto::Exit::Signal { signal }) => format!(" {signal}"),
        None => String::new(),
    };
    let attention = match &s.attention {
        Some(proto::Attention {
            state,
            kind: Some(kind),
            ..
        }) => format!("{state}:{kind}"),
        Some(attention) => attention.state.to_string(),
        None => String::new(),
    };
    emit(&format!(
        "{:<6} {:<12} {:<8}{:<9} {:<18} {:>3}x{:<3} {} {}\n",
        short_id(&s.id),
        s.label,
        s.status.to_string(),
        exit,
        attention,
        s.cols,
        s.rows,
        s.title,
        s.pwd
    ));
}

async fn serve(socket: PathBuf, args: ServeArgs) -> Result<(), Fail> {
    use tokio::signal::unix::{SignalKind, signal};

    let ServeArgs {
        tcp,
        ws: ws_bind,
        proxy_port,
        log_dir,
        preserve_env,
        remove_grace_ms,
        origin,
        tls_cert,
        tls_key,
        ring,
        scrollback,
        park_timing,
    } = args;
    let origins = origin
        .iter()
        .map(|o| server::ws::origin(o).map_err(Fail::Usage))
        .collect::<Result<Vec<_>, _>>()?;
    let tls_files = match (tls_cert, tls_key) {
        (Some(cert), Some(key)) => Some(server::tls::Source::Files { cert, key }),
        _ => None,
    };
    let socket = server::AbsolutePath::new(&socket)?;
    let mut config = server::default_config(socket.clone());
    if let Some(dir) = log_dir {
        std::fs::create_dir_all(&dir)?;
        config.log_dir = Some(dir);
    }
    config.preserve_env = preserve_env;
    config.limits.remove_grace = remove_grace_ms.unwrap_or(config.limits.remove_grace);
    if let Some(ring) = ring {
        config.limits.ring = ring;
    }
    if let Some(scrollback) = scrollback {
        config.limits.scrollback = scrollback;
    }
    if let Some(park) = park_timing {
        config.park = park;
    }
    config.version = env!("CARGO_PKG_VERSION").into();
    let registry = server::Registry::new(config)?;
    let needs_tailnet = tcp.is_some()
        || matches!(ws_bind, Some(WsBind::Port(_)))
        || (ws_bind.is_some() && tls_files.is_none());
    let tailnet = if needs_tailnet {
        let api = server::tailscale::LocalApi::discover()?;
        let status = api.status().await?;
        Some((api, status))
    } else {
        None
    };
    let mut tcp_listener = None;
    if let Some(port) = tcp {
        tcp_listener =
            Some(tokio::net::TcpListener::bind(tailnet_addr(tailnet.as_ref(), port)?).await?);
    }
    let mut ws_listener = None;
    if let Some(bind) = ws_bind {
        ws_listener = Some(bind_ws(bind, tls_files, tailnet.as_ref()).await?);
    }

    let mut tasks = tokio::task::JoinSet::new();
    let unix_listener = server::bind_unix(&socket)?;
    eprintln!("listening on {}", socket.display());
    tasks.spawn(server::serve_unix(unix_listener, registry.clone()));
    if let Some(listener) = tcp_listener {
        eprintln!("listening on tcp://{}", listener.local_addr()?);
        tasks.spawn(server::serve_tcp_unauthenticated(
            listener,
            registry.clone(),
        ));
    }
    if let Some(port) = proxy_port {
        let listener = tokio::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, port)).await?;
        eprintln!("proxy listening on ws://{}", listener.local_addr()?);
        tasks.spawn(server::ws::serve_proxy(listener, registry.clone()));
    }
    if let Some((listener, tls)) = ws_listener {
        eprintln!("listening on wss://{}", listener.local_addr()?);
        tasks.spawn(server::ws::serve_ws(
            listener,
            registry.clone(),
            tls,
            origins,
        ));
    }
    let mut terminate = signal(SignalKind::terminate())?;
    let mut hangup = signal(SignalKind::hangup())?;
    let result = tokio::select! {
        result = tasks.join_next() => result.unwrap().unwrap_or_else(|e| Err(std::io::Error::other(e))),
        _ = tokio::signal::ctrl_c() => Ok(()),
        _ = terminate.recv() => Ok(()),
        _ = hangup.recv() => Ok(()),
    };
    registry.stop().await;
    Ok(result?)
}

fn tailnet_addr(
    tailnet: Option<&(server::tailscale::LocalApi, server::tailscale::Status)>,
    port: u16,
) -> Result<SocketAddr, Error> {
    let (_, status) = tailnet.expect("needed, so requested");
    let ip = status
        .this
        .tailscale_ips
        .iter()
        .find(|ip| ip.is_ipv4())
        .or(status.this.tailscale_ips.first())
        .ok_or_else(|| Error::from(std::io::Error::other("this node has no tailnet address")))?;
    Ok(SocketAddr::new(*ip, port))
}

async fn bind_ws(
    bind: WsBind,
    tls_files: Option<server::tls::Source>,
    tailnet: Option<&(server::tailscale::LocalApi, server::tailscale::Status)>,
) -> Result<(tokio::net::TcpListener, std::sync::Arc<server::tls::Tls>), Error> {
    let addr = match bind {
        WsBind::Port(port) => tailnet_addr(tailnet, port)?,
        WsBind::Loopback(addr) => addr,
    };
    let source = if let Some(files) = tls_files {
        files
    } else {
        let (api, status) = tailnet.expect("needed, so requested");
        let domain = status.cert_domains.first().cloned().ok_or_else(|| {
            Error::from(std::io::Error::other(
                "this node has no certificate domain; pass --tls-cert and --tls-key",
            ))
        })?;
        server::tls::Source::Tailscale {
            api: api.clone(),
            domain,
        }
    };
    let tls = server::tls::Tls::start(source).await?;
    tokio::spawn(tls.clone().renew_forever());
    let listener = tokio::net::TcpListener::bind(addr).await?;
    Ok((listener, tls))
}

#[derive(Args)]
struct CreateArgs {
    #[arg(long)]
    label: Option<String>,
    #[arg(long)]
    cwd: Option<String>,
    #[arg(long)]
    cols: Option<u16>,
    #[arg(long)]
    rows: Option<u16>,
    /// `latest` (default): the most recent viewport report wins;
    /// `smallest`: the smallest viewport among the attachments; `fixed`:
    /// only resize changes the size.
    #[arg(long, value_parser = wire::<SizePolicy>)]
    size_policy: Option<SizePolicy>,
    /// Keep the session listed after it exits.
    #[arg(long)]
    keep: bool,
    /// Environment entries, `NAME=value`.
    #[arg(short = 'e', long = "env", value_parser = parse_env)]
    env: Vec<(String, String)>,
    /// Attach once created.
    #[arg(long, conflicts_with = "wait")]
    attach: bool,
    /// Wait for it to exit, from its first byte, and exit with its
    /// status.
    #[arg(long)]
    wait: bool,
    /// With `--wait`: give up after DUR (`500ms`, `10s`, `2m`).
    #[arg(long, value_name = "DUR", value_parser = parse_duration, requires = "wait")]
    timeout: Option<u64>,
    /// With `--attach`, press the prefix then `d` to detach, or twice to send the prefix.
    #[arg(long, default_value = DETACH_KEY, value_parser = parse_detach_key)]
    detach_key: u8,
    #[arg(last = true)]
    argv: Vec<String>,
}

#[derive(Args)]
struct SendArgs {
    /// The text, as typed.
    #[arg(conflicts_with_all = ["keys", "bytes"])]
    text: Option<String>,
    /// Press Enter after the text.
    #[arg(long, conflicts_with_all = ["bytes", "keys"])]
    enter: bool,
    /// Send the text (or stdin's bytes) as a paste: bracketed when the
    /// program asked for it, control bytes made harmless. Large pastes
    /// can span several requests without splitting valid UTF-8 characters.
    #[arg(long, conflicts_with = "keys")]
    paste: bool,
    /// Keys by name, encoded as the program expects them: `enter`,
    /// `tab`, `esc`, `up`, `f5`, `ctrl+c`, `shift+tab`, `alt+x`, `a`.
    #[arg(long, value_name = "KEY", num_args = 1.., conflicts_with = "bytes", value_parser = parse_key_name)]
    keys: Vec<String>,
    /// Read stdin as bytes. Send them unchanged unless paired with `--paste`.
    #[arg(long)]
    bytes: bool,
    #[command(flatten)]
    wait: WaitArgs,
}

#[derive(Args)]
struct ServeArgs {
    /// Accept WebSocket from a trusted proxy on IPv4 loopback. Requires X-Clankermux-Access.
    #[arg(long)]
    proxy_port: Option<u16>,
    /// Save raw output in DIR/<session>.log and enable `run`. The caller owns retention.
    #[arg(long, value_name = "DIR")]
    log_dir: Option<PathBuf>,
    /// Ignore client overrides of inherited environment variables for `create` and `run`.
    #[arg(long)]
    preserve_env: bool,
    /// Retain automatically removed sessions this long after exit.
    #[arg(long)]
    remove_grace_ms: Option<u64>,
    /// Also listen on the tailnet address, plaintext.
    #[arg(long, value_name = "PORT", num_args = 0..=1, default_missing_value = "7437")]
    tcp: Option<u16>,
    /// Also serve TLS WebSocket: `PORT` on the tailnet address, or
    /// `127.0.0.1:PORT` / `[::1]:PORT`.
    #[arg(
        long,
        value_name = "BIND",
        num_args = 0..=1,
        default_missing_value = "7438",
        value_parser = parse_ws_bind
    )]
    ws: Option<WsBind>,
    /// A page origin allowed on the WebSocket (repeatable); none
    /// refuses every page.
    #[arg(long, value_name = "ORIGIN", requires = "ws")]
    origin: Vec<String>,
    /// Certificate chain PEM; without it the node's Tailscale
    /// certificate is used.
    #[arg(long, value_name = "PATH", requires = "ws", requires = "tls_key")]
    tls_cert: Option<PathBuf>,
    /// Private key PEM.
    #[arg(long, value_name = "PATH", requires = "ws", requires = "tls_cert")]
    tls_key: Option<PathBuf>,
    /// Retained stream bytes per session (`4MiB`, `16M`, `4194304`). [default: 4MiB]
    #[arg(long, value_name = "SIZE", value_parser = parse_ring_size)]
    ring: Option<u64>,
    /// Scrollback bytes per session (`10MiB`, `64M`, `10485760`). [default: 10MiB]
    #[arg(long, value_name = "SIZE", value_parser = parse_byte_size)]
    scrollback: Option<u64>,
    /// When running sessions are parked, in seconds (fractions allowed),
    /// for tests: every session every INTERVAL, and a session that
    /// changed once it has been quiet for QUIET or BUSY after its first
    /// change, whichever comes first, but not within GAP of its last
    /// park. Also on the last detach and on stop. [default: 300,2,5,30]
    #[arg(long, value_name = "INTERVAL,QUIET,GAP,BUSY", value_parser = parse_park_timing)]
    park_timing: Option<server::ParkTiming>,
}

const MAX_JSON_INTEGER: u64 = (1 << 53) - 1;

fn parse_byte_size(spec: &str) -> Result<u64, String> {
    let invalid = || "not a byte size: 4MiB, 16M, 4194304".to_string();
    let spec = spec.trim();
    let split = spec
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(spec.len());
    let (digits, unit) = spec.split_at(split);
    let value: u64 = digits.parse().map_err(|_| invalid())?;
    let scale: u64 = match unit.trim().to_ascii_lowercase().as_str() {
        "" | "b" => 1,
        "k" | "kib" => 1024,
        "m" | "mib" => 1024 * 1024,
        "g" | "gib" => 1024 * 1024 * 1024,
        "kb" => 1000,
        "mb" => 1000 * 1000,
        "gb" => 1000 * 1000 * 1000,
        _ => return Err(invalid()),
    };
    let bytes = value.checked_mul(scale).ok_or_else(invalid)?;
    if bytes > MAX_JSON_INTEGER || usize::try_from(bytes).ok().is_none_or(|n| n == usize::MAX) {
        return Err(format!("byte size {spec:?} is too large"));
    }
    Ok(bytes)
}

fn parse_ring_size(spec: &str) -> Result<u64, String> {
    let bytes = parse_byte_size(spec)?;
    if bytes == 0 {
        return Err("ring size must be at least 1 byte".into());
    }
    Ok(bytes)
}

fn parse_park_timing(spec: &str) -> Result<server::ParkTiming, String> {
    const YEAR: f64 = 365.0 * 24.0 * 3600.0;
    let seconds: Vec<std::time::Duration> = spec
        .split(',')
        .map(|s| {
            s.trim()
                .parse::<f64>()
                .ok()
                .filter(|s| *s > 0.0 && *s <= YEAR)
                .map(std::time::Duration::from_secs_f64)
                .ok_or_else(|| format!("{s:?} is not a number of seconds above 0, up to a year"))
        })
        .collect::<Result<_, _>>()?;
    match seconds[..] {
        [interval, quiet, gap, busy] => Ok(server::ParkTiming {
            interval,
            quiet,
            gap,
            busy,
        }),
        _ => Err("four durations are needed: INTERVAL,QUIET,GAP,BUSY".into()),
    }
}

#[derive(Clone)]
enum WsBind {
    Port(u16),
    Loopback(SocketAddr),
}

fn parse_ws_bind(bind: &str) -> Result<WsBind, String> {
    if let Ok(port) = bind.parse::<u16>() {
        return Ok(WsBind::Port(port));
    }
    match bind.parse::<SocketAddr>() {
        Ok(addr) if addr.ip().is_loopback() => Ok(WsBind::Loopback(addr)),
        _ => Err("not a port on the tailnet address or a loopback address".into()),
    }
}

async fn relay(socket: PathBuf) -> Result<i32, Fail> {
    use tokio::io::AsyncWriteExt as _;
    let unix = tokio::net::UnixStream::connect(&socket)
        .await
        .map_err(|e| Fail::Unreachable(format!("cannot connect to {}: {e}", socket.display())))?;
    let (mut from_server, mut to_server) = unix.into_split();
    tokio::spawn(async move {
        let mut stdin = tokio::io::stdin();
        let _ = tokio::io::copy(&mut stdin, &mut to_server).await;
        let _ = to_server.shutdown().await;
    });
    let mut stdout = tokio::io::stdout();
    tokio::io::copy(&mut from_server, &mut stdout).await?;
    stdout.flush().await?;
    Ok(0)
}

fn text_chunks(text: &str, budget: usize) -> Vec<String> {
    let mut chunks = vec![String::new()];
    let mut size = 0;
    for c in text.chars() {
        let len = proto::json_char_len(c);
        if size + len > budget && size > 0 {
            chunks.push(String::new());
            size = 0;
        }
        chunks.last_mut().unwrap().push(c);
        size += len;
    }
    chunks
}

const PASTE_START: &[u8] = b"\x1b[200~";
const PASTE_END: &[u8] = b"\x1b[201~";

fn paste_boundary(data: &[u8], cut: usize) -> usize {
    let mut start = cut.saturating_sub(3);
    for chunk in data[start..data.len().min(cut + 3)].utf8_chunks() {
        let text = chunk.valid();
        if (start..start + text.len()).contains(&cut) {
            return start + text.floor_char_boundary(cut - start);
        }
        start += text.len() + chunk.invalid().len();
    }
    cut
}

fn byte_chunks(
    data: &[u8],
    limit: usize,
    paste: bool,
) -> Result<impl Iterator<Item = &[u8]>, Fail> {
    if paste
        && limit < 4
        && data
            .utf8_chunks()
            .any(|chunk| limit == 0 || chunk.valid().chars().any(|c| c.len_utf8() > limit))
    {
        return Err(Fail::Usage(
            "server limits leave too little room for a paste".into(),
        ));
    }
    let mut remaining = Some(data);
    Ok(std::iter::from_fn(move || {
        let bytes = remaining.take()?;
        if bytes.len() <= limit {
            return Some(bytes);
        }
        let end = if paste {
            paste_boundary(bytes, limit)
        } else {
            limit
        };
        let (piece, rest) = bytes.split_at(end);
        remaining = Some(rest);
        Some(piece)
    }))
}

async fn send_chunks(
    conn: &Connection,
    session: &str,
    requests: impl IntoIterator<Item = SendParams>,
    mut wait: Option<SendWait>,
) -> Result<Option<client::connection::Reply>, Error> {
    let mut requests = requests.into_iter().peekable();
    let mut pending = None;
    while let Some(mut params) = requests.next() {
        params.session = session.to_string();
        if let Some(wait) = wait.take() {
            if requests.peek().is_some() {
                server::WaitFacts::new(wait.until.clone()).map_err(|(code, message)| {
                    proto::ErrorMessage {
                        id: None,
                        code,
                        message,
                    }
                })?;
                pending = Some(conn.begin(
                    "send",
                    SendParams {
                        session: session.to_string(),
                        text: Some(String::new()),
                        wait: Some(wait),
                        ..Default::default()
                    },
                )?);
            } else {
                params.wait = Some(wait);
                return conn.begin("send", params).map(Some);
            }
        }
        conn.request("send", params).await?;
    }
    Ok(pending)
}

async fn finish_wait(
    conn: &Connection,
    reply: client::connection::Reply,
) -> Result<serde_json::Value, Fail> {
    let id = reply.id();
    let mut interrupt = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::interrupt())?;
    let finished = conn.finish(reply);
    tokio::pin!(finished);
    tracing::debug!(id, "wait ready for SIGINT");
    tokio::select! {
        outcome = &mut finished => Ok(outcome?),
        _ = interrupt.recv() => {
            let _ = conn.request("cancel", CancelParams { id }).await;
            match finished.await {
                Err(Error::Server(e)) if e.code == proto::ErrorCode::Cancelled => {
                    Err(Fail::Interrupted)
                }
                outcome => Ok(outcome?),
            }
        }
    }
}

fn wait_status(waited: &Waited) -> i32 {
    match (waited.reason, &waited.exit) {
        (WaitReason::Exited, Some(proto::Exit::Code { code })) => *code,
        (WaitReason::Exited, Some(proto::Exit::Signal { signal })) => {
            128 + server::pty::signal_by_name(signal)
                .map(rustix::process::Signal::as_raw)
                .or_else(|| signal.parse().ok())
                .unwrap_or(0)
        }
        (WaitReason::Exited, None) => 1,
        (WaitReason::Timeout, _) => EXIT_TIMEOUT,
        _ => 0,
    }
}

fn wait_line(waited: &Waited) -> String {
    let at = waited.at.offset;
    match (&waited.matched, &waited.exit, &waited.record) {
        (Some(m), _, _) => format!("matched {:?} at {}\n", m.text, m.offset),
        (_, Some(proto::Exit::Code { code }), _) => format!("exited {code}\n"),
        (_, Some(proto::Exit::Signal { signal }), _) => format!("exited SIG{signal}\n"),
        (_, _, Some(r)) => format!("status {} {:?}\n", r.state, r.id),
        _ => format!("{} at {at}\n", waited.reason),
    }
}

fn report_wait(json: bool, reply: &serde_json::Value, waited: &Waited) -> i32 {
    print(json, reply, |_| emit(&wait_line(waited)));
    wait_status(waited)
}

async fn wait_request(
    conn: &Connection,
    params: WaitParams,
) -> Result<(serde_json::Value, Waited), Fail> {
    let reply = conn.begin("wait", params)?;
    let reply = finish_wait(conn, reply).await?;
    let waited: Waited = serde_json::from_value(reply.clone())
        .map_err(|e| Error::Protocol(format!("wait reply: {e}")))?;
    Ok((reply, waited))
}

async fn tail(
    conn: &Connection,
    session: Session,
    after: Option<u64>,
    follow: bool,
    json: bool,
) -> Result<(), Error> {
    let stop_at = (!follow).then_some(session.offset);
    let mut wait_after = session.offset;
    let session = session.id;
    let ctrl_c = tokio::signal::ctrl_c();
    tokio::pin!(ctrl_c);
    let mut warn = after.is_some();
    let mut after = after.unwrap_or(0);
    let mut ended = false;
    let mut first = true;
    loop {
        let request = conn.call::<_, Tail>(
            "tail",
            TailParams {
                session: session.clone(),
                after,
                max_bytes: None,
            },
        );
        let page = tokio::select! {
            page = request => page?,
            _ = &mut ctrl_c => return Ok(()),
        };
        if warn && page.truncated {
            eprintln!(
                "clankermux: the stream before offset {} is no longer kept",
                page.start_offset
            );
        }
        if json {
            if first || page.next_offset != page.start_offset {
                emit(&format!("{}\n", serde_json::to_string(&page).unwrap()));
            }
        } else {
            emit(&page.text);
        }
        first = false;
        warn = true;
        after = page.next_offset;
        if stop_at.is_some_and(|end| after >= end) {
            return Ok(());
        }
        if !page.complete {
            continue;
        }
        if !follow || ended {
            return Ok(());
        }
        let wait = conn.call::<_, Waited>(
            "wait",
            WaitParams {
                session: session.clone(),
                until: Until {
                    exited: Some(true),
                    output: Some(OutputMatch {
                        text: None,
                        regex: Some(r"(?s-u).\z".into()),
                    }),
                    ..Default::default()
                },
                after: Some(CursorParams {
                    offset: after.max(wait_after),
                    marker: 0,
                }),
                timeout_ms: None,
            },
        );
        let waited = tokio::select! {
            waited = wait => waited?,
            _ = &mut ctrl_c => return Ok(()),
        };
        wait_after = waited.at.offset;
        ended = waited.reason == WaitReason::Exited;
    }
}

async fn api(conn: &Connection, command: ApiCommand, json: bool) -> Result<i32, Fail> {
    match command {
        ApiCommand::List => {
            let catalog: Catalog = conn.call("describe", DescribeParams::default()).await?;
            let methods: Vec<serde_json::Value> = catalog
                .methods
                .iter()
                .map(
                    |m| serde_json::json!({"name": m.name, "class": m.class, "access": m.access, "summary": m.summary}),
                )
                .collect();
            print(json, &methods, |_| {
                let width = catalog.methods.iter().map(|m| m.name.len()).max();
                for m in &catalog.methods {
                    emit(&format!(
                        "{:<width$}  {:<8}  {:<8}  {}\n",
                        m.name,
                        m.class.to_string(),
                        m.access.to_string(),
                        m.summary,
                        width = width.unwrap_or(0)
                    ));
                }
            });
        }
        ApiCommand::Describe { method } => {
            let params = DescribeParams {
                method: Some(method),
            };
            let one: Description = conn.call("describe", params).await?;
            print(json, &one, |one| emit(&proto::render::method(one)));
        }
        ApiCommand::Call { method, params } => {
            let reply = conn.begin(&method, params)?;
            let result = finish_wait(conn, reply).await.map_err(|fail| match fail {
                Fail::Client(Error::Server(e)) if e.code == proto::ErrorCode::NoSuchSession => {
                    Fail::Target(format!("{}: {}", e.code, e.message))
                }
                other => other,
            })?;
            emit_json(&result);
        }
    }
    Ok(0)
}

async fn run(cli: Cli) -> Result<i32, Fail> {
    let json = cli.json;
    if cli.skill
        || matches!(
            cli.command,
            Some(Command::Skill {
                command: SkillCommand::Show
            })
        )
    {
        emit(SKILL);
        return Ok(0);
    }
    let command = match (cli.stdio, cli.command) {
        (true, None) => None,
        (true, Some(_)) => return Err(Fail::Usage("--stdio takes no command".into())),
        (false, None) => {
            return Err(Fail::Usage("a command is required; see --help".into()));
        }
        (false, Some(Command::Licenses)) => {
            emit(LICENSES);
            return Ok(0);
        }
        (false, Some(command)) => Some(command),
    };
    if let Some(Command::Serve(carriers)) = command {
        if cli.connect.is_some() || cli.ssh.is_some() {
            return Err(Fail::Usage(
                "serve runs locally; --connect and --ssh do not apply".into(),
            ));
        }
        let socket = cli.socket.unwrap_or_else(server::socket_path);
        serve(socket, carriers).await?;
        return Ok(0);
    }
    let socket = cli
        .socket
        .or_else(|| {
            std::env::var_os(SOCKET_ENV)
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
        })
        .unwrap_or_else(server::socket_path);
    let Some(command) = command else {
        return relay(socket).await;
    };
    let target = Target {
        session: cli.session,
        here: cli.connect.is_none()
            && cli.ssh.is_none()
            && std::env::var_os(SOCKET_ENV).is_some_and(|env| env == socket.as_os_str()),
    };
    let endpoint = match (cli.connect, cli.ssh) {
        (Some(addr), _) => Endpoint::Tcp(addr),
        (None, Some(destination)) => Endpoint::Ssh(destination),
        (None, None) => Endpoint::Unix(socket),
    };
    let conn = connect(&endpoint).await.map_err(|e| match e {
        Error::Io(_) | Error::Closed => {
            Fail::Unreachable(format!("cannot connect to {endpoint}: {e}"))
        }
        other => other.into(),
    })?;
    dispatch(conn, endpoint, &target, json, command).await
}

async fn dispatch(
    conn: Connection,
    endpoint: Endpoint,
    target: &Target,
    json: bool,
    command: Command,
) -> Result<i32, Fail> {
    match command {
        Command::Serve(_) | Command::Skill { .. } | Command::Licenses => unreachable!(),
        Command::Api { command } => return api(&conn, command, json).await,
        Command::Create(args) => return create(conn, endpoint, json, args).await,
        Command::List => {
            let sessions = all_sessions(&conn).await?;
            print(json, &sessions, |sessions| {
                sessions.iter().for_each(session_line);
            });
        }
        Command::Inspect => {
            let mut session = resolve(&conn, target).await?;
            if session.program_status.is_none() {
                session = conn
                    .call(
                        "inspect",
                        SessionParams {
                            session: session.id,
                        },
                    )
                    .await?;
            }
            emit_json(&session);
        }
        Command::Attach {
            read_only,
            detach_key,
        } => {
            let session = resolve(&conn, target).await?.id;
            let code = attach::run(
                attach::Options {
                    endpoint,
                    session,
                    read_only,
                    detach_key,
                },
                conn,
            )
            .await?;
            return Ok(code);
        }
        Command::End => {
            let session = resolve(&conn, target).await?.id;
            conn.request("end", SessionParams { session }).await?;
        }
        Command::Signal { signal } => {
            let session = resolve(&conn, target).await?.id;
            conn.request("signal", SignalParams { session, signal })
                .await?;
        }
        Command::Remove => {
            let session = resolve(&conn, target).await?.id;
            conn.request("remove", SessionParams { session }).await?;
        }
        Command::Label { label } => {
            let session = resolve(&conn, target).await?.id;
            let updated: Session = conn.call("label", LabelParams { session, label }).await?;
            print(json, &updated, |_| {});
        }
        Command::Resize { size, policy } => resize(&conn, target, size, policy).await?,
        Command::Detach { channel, reason } => {
            let session = resolve(&conn, target).await?.id;
            let params = DetachParams {
                session,
                channel,
                reason,
            };
            conn.request("detach", params).await?;
        }
        Command::Read {
            scrollback,
            format,
            scope,
        } => {
            let session = resolve(&conn, target).await?.id;
            let params = ReadParams {
                session,
                scrollback,
                format,
                scope,
            };
            let read: Read = conn.call("read", params).await?;
            print(json, &read, |read| emit(&read.text));
        }
        Command::Tail { after, follow } => {
            let session = resolve(&conn, target).await?;
            tail(&conn, session, after, follow, json).await?;
        }
        Command::Send(args) => return send(&conn, target, json, args).await,
        Command::Wait { wait } => return wait_for(&conn, target, json, &wait).await,
        Command::Ack { ids } => ack(&conn, target, json, ids).await?,
        Command::Events { after, incarnation } => events(&conn, after, incarnation, json).await?,
    }
    Ok(0)
}

async fn resize(
    conn: &Connection,
    target: &Target,
    size: Option<Sides>,
    policy: Option<SizePolicy>,
) -> Result<(), Fail> {
    let session = resolve(conn, target).await?.id;
    let (cols, rows) = size.unwrap_or_default();
    let params = ResizeParams {
        session,
        cols,
        rows,
        policy,
    };
    conn.request("resize", params).await?;
    Ok(())
}

async fn ack(conn: &Connection, target: &Target, json: bool, ids: Vec<String>) -> Result<(), Fail> {
    let session = resolve(conn, target).await?.id;
    let params = AckParams {
        session,
        record_ids: (!ids.is_empty()).then_some(ids),
    };
    let acked: Acked = conn.call("ack", params).await?;
    print(json, &acked, |_| {});
    Ok(())
}

async fn create(
    conn: Connection,
    endpoint: Endpoint,
    json: bool,
    args: CreateArgs,
) -> Result<i32, Fail> {
    let CreateArgs {
        label,
        cwd,
        cols,
        rows,
        size_policy,
        keep,
        env,
        attach,
        wait,
        timeout,
        detach_key,
        argv,
    } = args;
    let params = CreateParams {
        label,
        argv: (!argv.is_empty()).then_some(argv),
        cwd,
        env: Some(env.into_iter().collect()),
        cols,
        rows,
        on_exit: keep.then_some(OnExit::Keep),
        size_policy,
    };
    let created: Session = conn.call("create", params).await?;
    if attach {
        let code = attach::run(
            attach::Options {
                endpoint,
                session: created.id,
                read_only: false,
                detach_key,
            },
            conn,
        )
        .await?;
        return Ok(code);
    }
    if wait {
        let (reply, waited) = wait_request(
            &conn,
            WaitParams {
                session: created.id.clone(),
                until: Until {
                    exited: Some(true),
                    ..Default::default()
                },
                after: Some(CursorParams {
                    offset: 0,
                    marker: 0,
                }),
                timeout_ms: timeout,
            },
        )
        .await?;
        let both = serde_json::json!({"session": created, "wait": reply});
        return Ok(report_wait(json, &both, &waited));
    }
    print(json, &created, |s| emit(&format!("{}\n", s.id)));
    Ok(0)
}

async fn send(conn: &Connection, target: &Target, json: bool, args: SendArgs) -> Result<i32, Fail> {
    let SendArgs {
        text,
        enter,
        paste,
        keys,
        bytes,
        wait,
    } = args;
    let session = resolve(conn, target).await?.id;
    let until = wait.conditions.until();
    let wait = (until != Until::default()).then_some(SendWait {
        until,
        timeout_ms: wait.timeout,
    });
    let limits = &conn.welcome.limits;
    let bracket = if paste {
        PASTE_START.len() + PASTE_END.len()
    } else {
        0
    };
    let queue = proto::cap(limits.input_queue);
    let mut budget = proto::cap(limits.control_body.min(limits.max_frame)).saturating_sub(1024);
    if let Some(wait) = &wait {
        budget = budget.saturating_sub(serde_json::to_vec(wait).unwrap().len());
        if budget < proto::json_char_len('\0') {
            return Err(Fail::Usage("wait leaves no room for input".into()));
        }
    }
    let queue_space = queue.saturating_sub(bracket);
    let pending = if bytes {
        let mut data = Vec::new();
        std::io::stdin().read_to_end(&mut data)?;
        let limit = if paste {
            (budget / 4 * 3).min(queue_space)
        } else {
            (budget.min(queue_space) / 4 * 3).max(1)
        };
        let requests = byte_chunks(&data, limit, paste)?.map(|piece| SendParams {
            data: Some(base64::engine::general_purpose::STANDARD.encode(piece)),
            paste,
            ..Default::default()
        });
        send_chunks(conn, &session, requests, wait).await?
    } else {
        let budget = budget.min(queue_space).max(1);
        let mut keys = keys;
        let mut text = text;
        if enter {
            match &mut text {
                Some(text) if !paste => text.push('\r'),
                _ => keys.push("enter".into()),
            }
        }
        let requests = text
            .into_iter()
            .flat_map(|text| text_chunks(&text, budget))
            .map(|text| SendParams {
                text: Some(text),
                paste,
                ..Default::default()
            })
            .chain((!keys.is_empty()).then_some(SendParams {
                keys: Some(keys),
                ..Default::default()
            }));
        send_chunks(conn, &session, requests, wait).await?
    };
    if let Some(reply) = pending {
        let reply = finish_wait(conn, reply).await?;
        let sent: Sent = serde_json::from_value(reply.clone())
            .map_err(|e| Error::Protocol(format!("send reply: {e}")))?;
        let waited = sent
            .wait
            .ok_or_else(|| Error::Protocol("send reply without its wait".into()))?;
        return Ok(report_wait(json, &reply, &waited));
    }
    Ok(0)
}

async fn wait_for(
    conn: &Connection,
    target: &Target,
    json: bool,
    wait: &WaitArgs,
) -> Result<i32, Fail> {
    let session = resolve(conn, target).await?.id;
    let (reply, waited) = wait_request(
        conn,
        WaitParams {
            session,
            until: wait.conditions.until(),
            after: None,
            timeout_ms: wait.timeout,
        },
    )
    .await?;
    Ok(report_wait(json, &reply, &waited))
}

async fn events(
    conn: &Connection,
    after: Option<u64>,
    incarnation: Option<String>,
    json: bool,
) -> Result<(), Fail> {
    let mut events = conn.events();
    let params = SubscribeParams {
        after,
        incarnation: after.map(|_| incarnation.unwrap_or_else(|| conn.welcome.incarnation.clone())),
    };
    let subscribed: Subscribed = conn.call("subscribe", params).await?;
    eprintln!(
        "clankermux: incarnation {}, latest event {}",
        conn.welcome.incarnation, subscribed.latest
    );
    let sessions = match subscribed.sessions {
        Some(sessions) => {
            let page = Page {
                sessions,
                next: subscribed.next,
            };
            Some(following_pages(conn, page).await?)
        }
        None if subscribed.gap == Some(true) => {
            eprintln!(
                "clankermux: events after {} are gone; the sessions follow",
                after.unwrap_or_default()
            );
            Some(all_sessions(conn).await?)
        }
        None => None,
    };
    if let Some(sessions) = sessions {
        print(json, &sessions, |sessions| {
            sessions.iter().for_each(session_line);
        });
    }
    loop {
        tokio::select! {
            event = events.recv() => match event {
                Some(event) => emit(&format!("{}\n", serde_json::to_string(&event).unwrap())),
                None => return Err(conn.ended().unwrap_or(Error::Closed).into()),
            },
            _ = tokio::signal::ctrl_c() => break,
        }
    }
    Ok(())
}

#[tokio::main]
async fn main() {
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("warn")),
        )
        .with_writer(std::io::stderr)
        .init();
    let code = match run(Cli::parse()).await {
        Ok(code) => code,
        Err(fail) => {
            let (message, code) = match fail {
                Fail::Usage(message) => (message, EXIT_USAGE),
                Fail::Client(err) => (err.to_string(), 1),
                Fail::Target(message) => (message, EXIT_TARGET),
                Fail::Unreachable(message) => (message, EXIT_UNREACHABLE),
                Fail::Interrupted => ("cancelled".into(), EXIT_INTERRUPTED),
            };
            eprintln!("clankermux: {message}");
            code
        }
    };
    // Tokio waits for blocking stdin reads on runtime shutdown, even after detach.
    std::process::exit(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_skill_lists_the_cli_exit_codes() {
        let codes: Vec<&str> = SKILL
            .lines()
            .skip_while(|line| !line.ends_with("| Meaning |"))
            .skip(2)
            .take_while(|line| line.starts_with('|'))
            .map(|row| row.split('|').nth(1).unwrap().trim())
            .collect();
        let expected = [
            0,
            1,
            EXIT_USAGE,
            EXIT_TARGET,
            EXIT_UNREACHABLE,
            EXIT_TIMEOUT,
            EXIT_INTERRUPTED,
        ]
        .map(|code| code.to_string());
        assert_eq!(codes[..expected.len()], expected);
        assert_eq!(codes[expected.len()..], ["child's"]);
    }

    #[test]
    fn byte_sizes_parse_binary_and_decimal_units() {
        assert_eq!(parse_byte_size("0"), Ok(0));
        assert_eq!(parse_byte_size("4194304"), Ok(4 * 1024 * 1024));
        assert_eq!(parse_byte_size("4194304B"), Ok(4 * 1024 * 1024));
        assert_eq!(parse_byte_size("64k"), Ok(64 * 1024));
        assert_eq!(parse_byte_size("64KiB"), Ok(64 * 1024));
        assert_eq!(parse_byte_size("16M"), Ok(16 * 1024 * 1024));
        assert_eq!(parse_byte_size("16MiB"), Ok(16 * 1024 * 1024));
        assert_eq!(parse_byte_size("1g"), Ok(1024 * 1024 * 1024));
        assert_eq!(parse_byte_size("1GiB"), Ok(1024 * 1024 * 1024));
        assert_eq!(parse_byte_size("10KB"), Ok(10_000));
        assert_eq!(parse_byte_size("10MB"), Ok(10_000_000));
        assert_eq!(parse_byte_size("2GB"), Ok(2_000_000_000));
        assert!(parse_byte_size("").is_err());
        assert!(parse_byte_size("-1").is_err());
        assert!(parse_byte_size("1.5M").is_err());
        assert!(parse_byte_size("10TB").is_err());
        assert!(parse_byte_size("1000000000GiB").is_err());
        assert!(parse_byte_size(&(MAX_JSON_INTEGER + 1).to_string()).is_err());
        assert!(parse_ring_size("0").is_err());
        assert_eq!(parse_ring_size("1"), Ok(1));
        assert_eq!(parse_ring_size("8MiB"), Ok(8 * 1024 * 1024));
    }
}

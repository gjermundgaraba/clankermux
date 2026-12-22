use std::collections::BTreeMap;
use std::os::fd::OwnedFd;
use std::time::Duration;

use base64::Engine as _;
use client::{Connection, connection::hello};
use proto::*;
use serde_json::json;
use tokio::io::unix::AsyncFd;
use tokio::io::{AsyncBufReadExt as _, AsyncReadExt as _, AsyncWriteExt as _, BufReader};
use tokio::process::Child;

use testkit::Server;

fn start() -> Server {
    Server::start(Limits::default())
}

async fn run_status(args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let mut command = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"));
    command
        .args(args)
        .env_remove("CLANKERMUX_SESSION")
        .env_remove("CLANKERMUX_SOCKET")
        .envs(env.iter().copied());
    let output = command.output().await.unwrap();
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

async fn run_on(socket: &str, args: &[&str]) -> (i32, String, String) {
    let mut all = vec!["--socket", socket];
    all.extend_from_slice(args);
    run_status(&all, &[]).await
}

async fn run(args: &[&str], env: &[(&str, &str)]) -> String {
    let (code, stdout, stderr) = run_status(args, env).await;
    assert_eq!(code, 0, "{stderr}");
    stdout
}

async fn connect(server: &Server) -> Connection {
    Connection::connect_unix(&server.socket, hello("test", Some(ghostty_vt::ENGINE)))
        .await
        .unwrap()
}

async fn create(conn: &Connection, params: serde_json::Value) -> Session {
    conn.call("create", params).await.unwrap()
}

async fn inspect(conn: &Connection, id: &str) -> Session {
    conn.call("inspect", json!({"session": id})).await.unwrap()
}

async fn wait_session(conn: &Connection, id: &str, ok: impl Fn(&Session) -> bool) -> Session {
    let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
    loop {
        let session = inspect(conn, id).await;
        if ok(&session) {
            return session;
        }
        assert!(tokio::time::Instant::now() < deadline, "{session:?}");
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
}

struct Term {
    master: AsyncFd<OwnedFd>,
    seen: Vec<u8>,
    child: Child,
}

impl Term {
    fn attach(server: &Server, cols: u16, rows: u16, args: &[&str]) -> Term {
        let mut command = vec![
            env!("CARGO_BIN_EXE_clankermux").to_string(),
            "--socket".to_string(),
            server.socket.to_str().unwrap().to_string(),
            "attach".to_string(),
        ];
        command.extend(args.iter().map(ToString::to_string));
        let (pty, child) =
            server::pty::spawn(&command, server.dir.path(), &BTreeMap::new(), cols, rows).unwrap();
        Term {
            master: pty.master,
            seen: Vec::new(),
            child,
        }
    }

    async fn read_until(&mut self, needle: &[u8]) -> Vec<u8> {
        let mut buf = [0u8; 4096];
        let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
        loop {
            if self.seen.windows(needle.len()).any(|w| w == needle) {
                return std::mem::take(&mut self.seen);
            }
            let mut guard = tokio::time::timeout_at(deadline, self.master.readable())
                .await
                .unwrap_or_else(|_| {
                    panic!(
                        "{:?} not seen in {:?}",
                        String::from_utf8_lossy(needle),
                        String::from_utf8_lossy(&self.seen)
                    )
                })
                .unwrap();
            match guard
                .try_io(|fd| rustix::io::read(fd.get_ref(), &mut buf).map_err(std::io::Error::from))
            {
                Ok(Ok(0) | Err(_)) => panic!(
                    "the terminal closed before {:?}: {:?}",
                    String::from_utf8_lossy(needle),
                    String::from_utf8_lossy(&self.seen)
                ),
                Ok(Ok(n)) => self.seen.extend_from_slice(&buf[..n]),
                Err(_would_block) => {}
            }
        }
    }

    fn write(&self, bytes: &[u8]) {
        let n = rustix::io::write(self.master.get_ref(), bytes).unwrap();
        assert_eq!(n, bytes.len());
    }

    async fn detach(&mut self) -> Vec<u8> {
        self.write(b"\x1c");
        self.write(b"d");
        let out = self.read_until(b"[clankermux: detached]").await;
        assert!(
            out.windows(RESET_TAIL.len()).any(|w| w == RESET_TAIL),
            "the outer terminal is reset before the message"
        );
        out
    }

    async fn exit_code(&mut self) -> i32 {
        tokio::time::timeout(Duration::from_secs(10), self.child.wait())
            .await
            .unwrap()
            .unwrap()
            .code()
            .unwrap()
    }
}

const RESET_TAIL: &[u8] = b"\x1b[?2026l\x1b[?25h";
const CLEAR: &[u8] = b"\x1b[H\x1b[2J";

fn count(haystack: &[u8], needle: &[u8]) -> usize {
    haystack
        .windows(needle.len())
        .filter(|w| *w == needle)
        .count()
}

#[tokio::test(flavor = "multi_thread")]
async fn typing_changes_the_pty_size_before_the_first_key() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/sh", "-c", "stty raw -echo; echo ready; dd bs=1 count=1 >/dev/null 2>&1; stty size; cat"]})).await;
    let args = ["-s", &session.id];
    let mut large = Term::attach(&server, 96, 30, &args);
    large.read_until(b"ready").await;
    let mut small = Term::attach(&server, 80, 24, &args);
    small.read_until(b"ready").await;
    let before = inspect(&conn, &session.id).await;
    assert_eq!((before.cols, before.rows), (80, 24));
    let owner = before.attachments[0].channel;
    large.write(b"x");
    large.read_until(b"30 96").await;
    server::pty::set_size(small.master.get_ref(), 70, 20).unwrap();
    small.read_until(b"30 96").await;
    small.write(b"\x1b[7;9R\x1b[I\x1b[<64;1;2M");
    wait_session(&conn, &session.id, |s| {
        s.attachments[1].last_input.is_some()
    })
    .await;
    tokio::time::sleep(Duration::from_millis(80)).await;
    let s = inspect(&conn, &session.id).await;
    assert_eq!((s.cols, s.rows, s.size.owner), (96, 30, Some(owner)));
    assert_eq!(
        s.attachments[1].viewport,
        Some(Cells { cols: 80, rows: 24 })
    );
    small.write(b"\x1b[200~pasted\x1b[201~");
    wait_session(&conn, &session.id, |s| (s.cols, s.rows) == (70, 20)).await;
    small.detach().await;
    large.detach().await;
}

#[tokio::test(flavor = "multi_thread")]
async fn automatic_open_only_reports_a_window_changed_offline() {
    let mut server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv":["/bin/cat"]})).await;
    let socket = std::mem::take(&mut server.socket);
    server.socket = server.dir.path().join("reconnect");
    let relay = tokio::net::UnixListener::bind(&server.socket).unwrap();
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id]);
    let forward = async || {
        let (mut viewer, _) = tokio::time::timeout(Duration::from_secs(10), relay.accept())
            .await
            .unwrap()
            .unwrap();
        let mut daemon = tokio::net::UnixStream::connect(&socket).await.unwrap();
        tokio::spawn(async move { tokio::io::copy_bidirectional(&mut viewer, &mut daemon).await })
            .abort_handle()
    };
    let first = forward().await;
    term.read_until(b"\x1b[?25h").await;
    first.abort();
    wait_session(&conn, &session.id, |s| s.attachments.is_empty()).await;
    conn.request("resize", json!({"session":session.id,"cols":100}))
        .await
        .unwrap();
    conn.request("send", json!({"session": session.id, "text": "reopened\n"}))
        .await
        .unwrap();
    let second = forward().await;
    term.read_until(b"reopened").await;
    tokio::time::sleep(Duration::from_millis(80)).await;
    let s = inspect(&conn, &session.id).await;
    assert_eq!(
        (s.cols, s.size.owner, s.attachments[0].viewport),
        (100, None, None)
    );
    second.abort();
    wait_session(&conn, &session.id, |s| s.attachments.is_empty()).await;
    server::pty::set_size(term.master.get_ref(), 90, 32).unwrap();
    let _third = forward().await;
    let s = wait_session(&conn, &session.id, |s| (s.cols, s.rows) == (90, 32)).await;
    assert_eq!(s.size.owner, Some(s.attachments[0].channel));
    term.detach().await;
}

async fn relay_open(
    server: &mut Server,
    id: &str,
) -> (Term, testkit::Client, testkit::Client, u32) {
    let mut upstream = testkit::Client::connect(server).await;
    server.socket = server.dir.path().join("relay");
    let listener = tokio::net::UnixListener::bind(&server.socket).unwrap();
    let term = Term::attach(server, 90, 24, &["-s", id]);
    let (stream, _) = tokio::time::timeout(Duration::from_secs(10), listener.accept())
        .await
        .unwrap()
        .unwrap();
    let mut viewer = testkit::Client::over(stream);
    let channel = loop {
        let (header, payload) = viewer.recv().await.unwrap();
        upstream
            .send(header.frame_type, header.channel, &payload)
            .await;
        if header.frame_type == FrameType::Open {
            break header.channel;
        }
        let (reply, body) = upstream.recv_on(0).await;
        viewer.send(reply.frame_type, 0, &body).await;
    };
    (term, viewer, upstream, channel)
}

async fn expect_typed(viewer: &mut testkit::Client, channel: u32, expected: &[u8]) {
    let (header, claim) = viewer.recv_on(channel).await;
    assert_eq!(header.frame_type, FrameType::Viewport);
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&claim).unwrap(),
        json!({"cols":90,"rows":24,"intent":"claim"})
    );
    let (header, input) = viewer.recv_on(channel).await;
    assert_eq!(header.frame_type, FrameType::Input);
    assert_eq!(input, expected);
}

#[tokio::test(flavor = "multi_thread")]
async fn resize_during_bootstrap_passes_output_once_and_filters_the_outer_reply() {
    let mut server = start();
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({"argv": ["/bin/sleep", "60"], "cols": 80, "rows": 24, "size_policy": "fixed"}),
    )
    .await;
    let (mut term, mut viewer, mut upstream, channel) = relay_open(&mut server, &session.id).await;
    let boot = upstream.bootstrap(channel).await;
    viewer
        .send_json(FrameType::Attached, channel, &json!(boot.attached))
        .await;
    viewer.send(FrameType::Snapshot, channel, &boot.ready).await;
    viewer.send(FrameType::SnapshotReady, channel, &[]).await;
    conn.request("resize", json!({"session": session.id, "cols": 90}))
        .await
        .unwrap();
    server
        .registry
        .get(&session.id)
        .unwrap()
        .lock()
        .unwrap()
        .output(b"once\x1b[6n");
    for kind in [FrameType::Resized, FrameType::Output] {
        let (header, bytes) = upstream.recv_on(channel).await;
        assert_eq!(header.frame_type, kind);
        viewer.send(kind, channel, &bytes).await;
    }
    viewer.send(FrameType::Snapshot, channel, &boot.rest).await;
    viewer.send(FrameType::SnapshotEnd, channel, &[]).await;

    let mut out = term.read_until(b"\x1b[6n").await;
    term.write(b"\x1b[1;5Rx");
    expect_typed(&mut viewer, channel, b"x").await;
    let start = tokio::time::Instant::now();
    out.extend(
        tokio::time::timeout(Duration::from_secs(2), term.detach())
            .await
            .unwrap(),
    );
    let (close, _) = viewer.recv_on(channel).await;
    assert_eq!(close.frame_type, FrameType::Close);
    assert!(start.elapsed() >= Duration::from_millis(500));
    assert_eq!(count(&out, b"once"), 1);
    assert_eq!(count(&out, b"\x1b[6n"), 1);
    assert_eq!(term.exit_code().await, 0);
}

#[tokio::test(flavor = "multi_thread")]
async fn detach_waits_through_an_input_error_until_the_attachment_ends() {
    for (kind, body) in [
        (FrameType::Closed, json!({"reason":"closed"})),
        (
            FrameType::Error,
            json!({"code":"too_slow", "message":"gap"}),
        ),
    ] {
        let mut server = start();
        let conn = connect(&server).await;
        let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
        let (mut term, mut viewer, _upstream, channel) = relay_open(&mut server, &session.id).await;
        let mixed = b"\x1b[1;2Rx";
        term.write(mixed);
        expect_typed(&mut viewer, channel, mixed).await;
        term.write(b"last\x1cd");
        expect_typed(&mut viewer, channel, b"last").await;
        assert_eq!(viewer.recv_on(channel).await.0.frame_type, FrameType::Close);
        viewer
            .send_json(
                FrameType::Error,
                channel,
                &json!({"code":"input_overflow", "message":"first refused"}),
            )
            .await;
        assert!(
            tokio::time::timeout(Duration::from_millis(75), term.child.wait())
                .await
                .is_err(),
            "a refused INPUT does not end the attachment"
        );
        viewer.send_json(kind, channel, &body).await;
        tokio::time::timeout(
            Duration::from_millis(300),
            term.read_until(b"[clankermux: detached]"),
        )
        .await
        .unwrap();
        assert_eq!(term.exit_code().await, 0);
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn detach_keeps_only_the_input_before_the_shortcut() {
    let server = start();
    let conn = connect(&server).await;
    for read_only in [true, false] {
        let received = server.dir.path().join(format!("received-{read_only}"));
        let session = create(
            &conn,
            json!({
                "argv": ["/bin/sh", "-c",
                    "stty raw -echo; printf READY; IFS= read -r line; printf %s \"$line\" > \"$1\"",
                    "sh", received], "on_exit": "keep"
            }),
        )
        .await;
        let mut args = vec!["-s", session.id.as_str()];
        if read_only {
            args.push("--read-only");
        }
        let mut term = Term::attach(&server, 80, 24, &args);
        term.read_until(b"READY").await;
        term.write(b"echo hi\r\x1cdtrailing");
        term.read_until(b"[clankermux: detached]").await;
        assert_eq!(term.exit_code().await, 0);
        wait_session(&conn, &session.id, |s| s.attachments.is_empty()).await;
        conn.request("send", json!({"session":session.id, "text":"!\n"}))
            .await
            .unwrap();
        wait_session(&conn, &session.id, |s| s.exit.is_some()).await;
        let expected: &[u8] = if read_only { b"!" } else { b"echo hi\r!" };
        assert_eq!(std::fs::read(received).unwrap(), expected);
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn attach_types_and_detaches() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"], "cols": 80, "rows": 24})).await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id, "--detach-key", "C-a"]);
    term.read_until(b"\x1b[?25h").await;

    term.write(b"hello\n");
    term.read_until(b"hello\r\nhello\r\n").await;
    term.write(b"\x01\x01\n");
    term.read_until(b"^A\r\n").await;

    term.write(b"\x01d");
    let out = term.read_until(b"[clankermux: detached]").await;
    assert!(out.windows(RESET_TAIL.len()).any(|w| w == RESET_TAIL));
    assert_eq!(term.exit_code().await, 0);
    let inspected = wait_session(&conn, &session.id, |s| s.attachments.is_empty()).await;
    assert_eq!((inspected.cols, inspected.rows), (80, 24));
}

#[tokio::test(flavor = "multi_thread")]
async fn column_mode_changes_repaint_before_resuming_passthrough() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"], "cols": 80, "rows": 24})).await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id]);
    term.read_until(b"\x1b[?25h").await;
    let session = server.registry.get(&session.id).unwrap();
    session.lock().unwrap().output(b"\x1b[?40h\x1b[?3hwide");
    let out = term.read_until(b"wide").await;
    assert_eq!(count(&out, CLEAR), 1);

    session.lock().unwrap().output(b"\x1b[?3lback\x1b[6n");
    let mut out = term.read_until(b"back").await;
    session.lock().unwrap().output(b"again\x07");
    out.extend(term.read_until(b"again\x07").await);
    assert_eq!(count(&out, CLEAR), 1);
    assert_eq!(count(&out, b"\x1b[6n"), 0);
    term.detach().await;
    assert_eq!(term.exit_code().await, 0);
}

#[tokio::test(flavor = "multi_thread")]
async fn repaint_clips_a_larger_session_to_the_bottom() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({"argv": ["/usr/bin/yes"], "cols": 100, "rows": 40}),
    )
    .await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id, "--read-only"]);
    let out = term.read_until(b"\x1b[24;1H").await;
    assert!(
        count(&out, CLEAR) >= 1,
        "{:?}",
        String::from_utf8_lossy(&out)
    );
    let out = term.read_until(b"\x1b[24;1H").await;
    let paints = count(&out, CLEAR);
    assert!(paints >= 1);
    assert!(
        count(&out, b"y\r\n") <= 24 * paints,
        "{:?}",
        String::from_utf8_lossy(&out)
    );

    term.detach().await;
    assert_eq!(term.exit_code().await, 0);
    let inspected = wait_session(&conn, &session.id, |s| s.attachments.is_empty()).await;
    assert_eq!((inspected.cols, inspected.rows), (100, 40), "read-only");
}

#[tokio::test(flavor = "multi_thread")]
async fn detaches_while_the_server_is_gone() {
    let mut server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"], "cols": 80, "rows": 24})).await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id]);
    term.read_until(b"\x1b[?25h").await;
    drop(conn);
    server.shutdown();
    tokio::time::sleep(Duration::from_millis(300)).await;
    term.write(b"lost");
    term.detach().await;
    assert_eq!(term.exit_code().await, 0);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_reconnect_retries_a_bare_close_and_ends_on_a_refusal() {
    let mut server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"], "cols": 80, "rows": 24})).await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id]);
    term.read_until(b"\x1b[?25h").await;
    drop(conn);
    server.shutdown();
    let _ = std::fs::remove_file(&server.socket);
    let listener = tokio::net::UnixListener::bind(&server.socket).unwrap();
    for _ in 0..2 {
        let (stream, _) = listener.accept().await.unwrap();
        drop(stream);
    }
    let (mut stream, _) = listener.accept().await.unwrap();
    let mut buf = [0u8; 1024];
    let n = tokio::io::AsyncReadExt::read(&mut stream, &mut buf)
        .await
        .unwrap();
    assert!(n > 0, "HELLO expected");
    let refusal = encode_frame(
        FrameType::Error,
        0,
        br#"{"code":"version_mismatch","message":"the stand-in speaks version 9"}"#,
    );
    tokio::io::AsyncWriteExt::write_all(&mut stream, &refusal)
        .await
        .unwrap();
    drop(stream);
    let out = term.read_until(b"version 9").await;
    assert!(
        String::from_utf8_lossy(&out).contains("version_mismatch"),
        "{}",
        String::from_utf8_lossy(&out)
    );
    assert_eq!(term.exit_code().await, 1);
}

#[tokio::test(flavor = "multi_thread")]
async fn attaching_to_an_exited_session_reports_its_exit() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({"argv": ["/bin/sh", "-c", "echo bye; exit 3"], "on_exit": "keep"}),
    )
    .await;
    wait_session(&conn, &session.id, |s| s.status == Status::Exited).await;
    let mut term = Term::attach(&server, 80, 24, &["-s", &session.id]);
    let out = term
        .read_until(b"[clankermux: session exited with code 3]")
        .await;
    assert!(
        count(&out, b"bye") >= 1,
        "the final screen is painted first"
    );
    assert_eq!(term.exit_code().await, 1);
}

#[tokio::test(flavor = "multi_thread")]
async fn connect_reaches_a_tcp_carrier() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"label": "over-tcp", "argv": ["/bin/cat"]})).await;
    let addr = server.listen_tcp().await.to_string();
    let listed = run(&["--connect", &addr, "list"], &[]).await;
    assert!(listed.contains("over-tcp"), "{listed}");
    let read = run(
        &["--connect", &addr, "--json", "read", "-s", &session.id],
        &[],
    )
    .await;
    assert!(read.contains("\"status\": \"running\""), "{read}");
}

#[tokio::test(flavor = "multi_thread")]
async fn ssh_relays_through_stdio() {
    let server = start();
    let conn = connect(&server).await;
    create(&conn, json!({"label": "over-ssh", "argv": ["/bin/cat"]})).await;
    let bin = server.dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    std::fs::write(
        bin.join("ssh"),
        format!(
            "#!/bin/sh\ntest \"$1 $2 $3\" = 'remote-host clankermux --stdio' || exit 9\n\
             exec {} --socket {} --stdio\n",
            env!("CARGO_BIN_EXE_clankermux"),
            server.socket.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(
        bin.join("ssh"),
        std::os::unix::fs::PermissionsExt::from_mode(0o755),
    )
    .unwrap();
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let listed = run(&["--ssh", "remote-host", "list"], &[("PATH", &path)]).await;
    assert!(listed.contains("over-ssh"), "{listed}");
}

#[tokio::test(flavor = "multi_thread")]
async fn the_relay_ends_when_the_server_side_does() {
    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("sock");
    let listener = tokio::net::UnixListener::bind(&socket).unwrap();
    let mut child = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket.to_str().unwrap(), "--stdio"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let (stream, _) = listener.accept().await.unwrap();
    drop(stream);
    let status = tokio::time::timeout(Duration::from_secs(5), child.wait())
        .await
        .expect("the relay exits")
        .unwrap();
    assert!(status.success(), "{status}");
}

#[tokio::test]
async fn websocket_flags_are_checked_before_serving() {
    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("sock");
    for args in [
        ["--ws", "nowhere"],
        ["--origin", "http://page.test"],
        ["--tls-cert", "c"],
        ["--tls-key", "k"],
    ] {
        let output = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
            .arg("--socket")
            .arg(&socket)
            .arg("serve")
            .args(args)
            .env("XDG_STATE_HOME", dir.path())
            .output()
            .await
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains("--ws"),
            "{stderr}"
        );
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn send_chunks_to_the_input_queue() {
    let server = Server::start(Limits {
        input_queue: 16,
        ..Limits::default()
    });
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let text = "0123456789abcdefghijklmnopqrstuvwxyz\n";
    run(
        &[
            "--socket",
            server.socket.to_str().unwrap(),
            "send",
            "-s",
            &session.id,
            text,
        ],
        &[],
    )
    .await;
    wait_session(&conn, &session.id, |s| s.offset >= 2 * text.len() as u64).await;
    let read: Read = conn
        .call("read", json!({"session": session.id}))
        .await
        .unwrap();
    assert!(read.text.contains(text), "{}", read.text);
}

#[tokio::test(flavor = "multi_thread")]
async fn byte_pastes_keep_utf8_together_or_fail_before_writing() {
    for (input_queue, character) in [(15, "€"), (16, "💚")] {
        let server = Server::start(Limits {
            input_queue,
            ..Limits::default()
        });
        let conn = connect(&server).await;
        let received = server.dir.path().join("received");
        let expected = [
            b"\x1b[200~\xff\x1b[201~\x1b[200~",
            character.as_bytes(),
            b"\x1b[201~",
        ]
        .concat();
        let session = create(&conn, json!({
            "argv": ["/bin/sh", "-c",
                "stty raw -echo; printf '\\033[?2004h'; exec dd bs=1 count=\"$1\" of=\"$2\" 2>/dev/null",
                "sh", expected.len().to_string(), received]
        })).await;
        wait_session(&conn, &session.id, |s| s.offset == 8).await;
        let paste = async |text: &str| {
            let input = server.dir.path().join("input");
            std::fs::write(&input, [b"\xff", text.as_bytes()].concat()).unwrap();
            tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
                .arg("--socket")
                .arg(&server.socket)
                .args(["send", "-s", &session.id, "--bytes", "--paste"])
                .stdin(std::fs::File::open(input).unwrap())
                .output()
                .await
                .unwrap()
        };
        if input_queue == 15 {
            let refused = paste("💚").await;
            assert_eq!(
                refused.status.code(),
                Some(2),
                "{}",
                String::from_utf8_lossy(&refused.stderr)
            );
        }
        let sent = paste(character).await;
        assert!(
            sent.status.success(),
            "{}",
            String::from_utf8_lossy(&sent.stderr)
        );
        wait_session(&conn, &session.id, |s| s.exit.is_some()).await;
        assert_eq!(std::fs::read(received).unwrap(), expected);
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn split_send_validates_and_arms_the_wait_before_writing() {
    let server = Server::start(Limits {
        input_queue: 32,
        ..Limits::default()
    });
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let socket = server.socket.to_str().unwrap();
    let text = "0123456789abcdefghijklmnopqrstuvwxyz";
    let id = &session.id;
    let send = |pattern| async move {
        run_on(
            socket,
            &[
                "send",
                "-s",
                id,
                text,
                "--paste",
                "--enter",
                "--timeout",
                "2s",
                "--match",
                pattern,
            ],
        )
        .await
    };
    let (code, _, err) = send("[").await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("invalid_request"), "{err}");
    let (code, out, err) = send("0123").await;
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "matched \"0123\" at 0\n");
    wait_session(&conn, &session.id, |s| s.offset >= 2 * text.len() as u64).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_refused_paste_must_not_submit_enter() {
    let server = Server::start(Limits {
        input_queue: 1,
        ..Limits::default()
    });
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({
            "argv": ["/bin/sh", "-c", "stty raw -echo; printf '\\033[?2004h'; exec cat"]
        }),
    )
    .await;
    let id = &session.id;
    let ready = wait_session(&conn, id, |s| s.offset == 8).await;
    let (code, _, err) = run_on(
        server.socket.to_str().unwrap(),
        &["send", "-s", id, "x", "--paste", "--enter", "--match", "ok"],
    )
    .await;
    assert_eq!(code, 1);
    assert!(err.contains("input_overflow"), "{err}");
    let sent: Sent = conn
        .call(
            "send",
            json!({
                "session": id, "text": "q",
                "wait": {"until": {"output":{"text":"q"}}, "timeout_ms": 2000}
            }),
        )
        .await
        .unwrap();
    assert_eq!(sent.wait.unwrap().matched.unwrap().offset, ready.offset);
}

#[tokio::test(flavor = "multi_thread")]
async fn send_sends_one_request_even_for_empty_text() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({"argv": ["/bin/sh", "-c", "exit 0"], "on_exit": "keep"}),
    )
    .await;
    wait_session(&conn, &session.id, |s| s.status == Status::Exited).await;
    let (code, _, stderr) = run_status(
        &[
            "--socket",
            server.socket.to_str().unwrap(),
            "send",
            "-s",
            &session.id,
            "",
        ],
        &[],
    )
    .await;
    assert_ne!(code, 0, "an exited session refuses a send");
    assert!(stderr.contains("not_running"));
}

fn serve_with(dir: &std::path::Path, extra: &[&str]) -> Child {
    tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .arg("--socket")
        .arg(dir.join("sock"))
        .args(["serve", "--park-timing", "3600,0.2,0.2,1"])
        .args(extra)
        .env("XDG_STATE_HOME", dir.join("state"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .kill_on_drop(true)
        .spawn()
        .unwrap()
}

fn serve(dir: &std::path::Path) -> Child {
    serve_with(dir, &[])
}

async fn connect_when_up(dir: &std::path::Path) -> Connection {
    let deadline = tokio::time::Instant::now() + Duration::from_secs(30);
    loop {
        match Connection::connect_unix(&dir.join("sock"), hello("test", Some(ghostty_vt::ENGINE)))
            .await
        {
            Ok(conn) => return conn,
            Err(err) => assert!(tokio::time::Instant::now() < deadline, "{err}"),
        }
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_killed_server_restores_what_was_parked_after_a_change() {
    let dir = tempfile::tempdir().unwrap();
    let mut first = serve(dir.path());
    let conn = connect_when_up(dir.path()).await;
    let session = create(&conn, json!({"argv": ["/bin/sh", "-c", "exec cat"]})).await;
    conn.request(
        "send",
        json!({"session": session.id, "data": "YmVmb3JlLXRoZS1raWxsCg=="}),
    )
    .await
    .unwrap();
    testkit::wait_parked_text(
        &dir.path().join("state/clankermux"),
        &session.id,
        "before-the-kill",
    )
    .await;
    drop(conn);
    first.kill().await.unwrap();

    let _second = serve(dir.path());
    let conn = connect_when_up(dir.path()).await;
    let restored = inspect(&conn, &session.id).await;
    assert_eq!(restored.status, Status::Restored);
    let read: Read = conn
        .call("read", json!({"session": session.id}))
        .await
        .unwrap();
    assert!(read.text.contains("before-the-kill"), "{}", read.text);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_session_argument_resolves_by_id_label_and_either_end() {
    let server = start();
    let conn = connect(&server).await;
    let alpha = create(&conn, json!({"label": "Alpha", "argv": ["/bin/cat"]})).await;
    let twins = [
        create(&conn, json!({"label": "twin", "argv": ["/bin/cat"]})).await,
        create(&conn, json!({"label": "TWIN", "argv": ["/bin/cat"]})).await,
    ];
    let socket = server.socket.to_str().unwrap();
    let label_of = |needle: &str| {
        let needle = needle.to_string();
        async move {
            let (code, out, err) = run_status(
                &["--socket", socket, "--json", "inspect", "-s", &needle],
                &[],
            )
            .await;
            assert_eq!(code, 0, "{needle}: {err}");
            serde_json::from_str::<Session>(&out).unwrap().label
        }
    };
    assert_eq!(label_of(&alpha.id).await, "Alpha");
    assert_eq!(label_of("alpha").await, "Alpha");
    assert_eq!(label_of(&alpha.id[..8]).await, "Alpha");
    assert_eq!(label_of(&alpha.id[alpha.id.len() - 6..]).await, "Alpha");

    let (code, _, err) = run_status(&["--socket", socket, "inspect", "-s", "Twin"], &[]).await;
    assert_eq!(code, 3, "{err}");
    for twin in &twins {
        assert!(err.contains(&twin.id[twin.id.len() - 6..]), "{err}");
    }
    assert!(!err.contains(&alpha.id[alpha.id.len() - 6..]), "{err}");
    let (code, _, err) = run_status(&["--socket", socket, "end", "-s", "nosuch"], &[]).await;
    assert_eq!(code, 3, "{err}");
    assert!(err.contains("Alpha") && err.contains("running"), "{err}");
    let (code, _, err) = run_status(&["--socket", socket, "end", "-s", &alpha.id[..3]], &[]).await;
    assert_eq!(code, 3, "{err}");

    let (code, out, err) = run_status(
        &["--socket", socket, "--json", "inspect"],
        &[
            ("CLANKERMUX_SESSION", &alpha.id),
            ("CLANKERMUX_SOCKET", socket),
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("Alpha"), "{out}");
    let (code, _, err) = run_status(&["--socket", socket, "inspect"], &[]).await;
    assert_eq!(code, 2, "{err}");
    let (code, _, err) = run_status(
        &["label", "renamed"],
        &[
            ("CLANKERMUX_SESSION", &alpha.id),
            ("CLANKERMUX_SOCKET", socket),
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    assert_eq!(inspect(&conn, &alpha.id).await.label, "renamed");
}

#[tokio::test(flavor = "multi_thread")]
async fn exit_codes_tell_failure_usage_target_and_server_apart() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let socket = server.socket.to_str().unwrap();
    let (code, _, err) = run_status(&["--socket", socket, "remove", "-s", &session.id], &[]).await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("running"), "{err}");
    let (code, _, _) = run_status(&["--socket", socket, "resize"], &[]).await;
    assert_eq!(code, 2);
    let (code, _, err) = run_status(
        &["--socket", socket, "resize", "-s", &session.id, "wide"],
        &[],
    )
    .await;
    assert_eq!(code, 2, "{err}");
    let (code, _, err) = run_status(&["--socket", socket, "read", "-s", "nothing-here"], &[]).await;
    assert_eq!(code, 3, "{err}");
    let dead = server.dir.path().join("no-server");
    let (code, _, err) = run_status(&["--socket", dead.to_str().unwrap(), "list"], &[]).await;
    assert_eq!(code, 4, "{err}");
    let (code, _, err) = run_status(
        &["--socket", socket, "resize", "-s", &session.id, "x30"],
        &[],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let resized = wait_session(&conn, &session.id, |s| s.rows == 30).await;
    assert_eq!(resized.cols, 80);
    let (code, out, _) = run_status(&["--socket", socket, "list"], &[]).await;
    assert_eq!(code, 0);
    assert!(
        out.starts_with(&session.id[session.id.len() - 6..]),
        "{out}"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn usage_is_checked_first_and_the_session_default_is_its_server_s() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let socket = server.socket.to_str().unwrap();
    let dead = server.dir.path().join("no-server");
    let dead = dead.to_str().unwrap();
    for args in [
        &["resize", "-s", "build", "wide"][..],
        &["wait", "-s", "build"],
        &["send", "-s", "build", "--keys", "esc", "nokey"],
        &["send", "-s", "build", "text", "--bytes"],
    ] {
        let (code, _, err) = run_status(&[&["--socket", dead], args].concat(), &[]).await;
        assert_eq!(code, 2, "{args:?}: {err}");
    }
    let inside = [
        ("CLANKERMUX_SESSION", session.id.as_str()),
        ("CLANKERMUX_SOCKET", socket),
    ];
    let (code, _, err) = run_status(&["label", "-s", "", "wrong"], &inside).await;
    assert_eq!(code, 2, "{err}");
    assert_eq!(inspect(&conn, &session.id).await.label, "");
    let (code, _, err) = run_status(&["send", "hello", "--enter"], &inside).await;
    assert_eq!(code, 0, "{err}");
    let elsewhere = [
        ("CLANKERMUX_SESSION", session.id.as_str()),
        ("CLANKERMUX_SOCKET", dead),
    ];
    let (code, _, err) = run_status(&["--socket", socket, "inspect"], &elsewhere).await;
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("not of this one"), "{err}");
    let (code, _, err) = run_status(&["--socket", socket, "inspect"], &inside).await;
    assert_eq!(code, 0, "{err}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_command_inside_a_session_reaches_its_server_and_session() {
    let dir = tempfile::tempdir().unwrap();
    let _server = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", "sock", "serve"])
        .current_dir(dir.path())
        .env("XDG_STATE_HOME", dir.path().join("state"))
        .env_remove("CLANKERMUX_SOCKET")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let conn = connect_when_up(dir.path()).await;
    let script = format!(
        "{} label from-inside && printf '<%s>' \"$CLANKERMUX_SOCKET\"; exec cat",
        env!("CARGO_BIN_EXE_clankermux")
    );
    let session = create(
        &conn,
        json!({"argv": ["/bin/sh", "-c", script], "cwd": "/"}),
    )
    .await;
    let labelled = wait_session(&conn, &session.id, |s| s.label == "from-inside").await;
    assert_eq!(labelled.id, session.id);
    let socket = std::fs::canonicalize(dir.path().join("sock")).unwrap();
    let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
    loop {
        let read: Read = conn
            .call("read", json!({"session": session.id}))
            .await
            .unwrap();
        let shown = read.text.replace('\n', "");
        let canonical = shown
            .split_once('<')
            .and_then(|(_, rest)| rest.split_once('>'))
            .map(|(path, _)| std::fs::canonicalize(path).unwrap());
        if let Some(path) = canonical {
            assert_eq!(path, socket, "{shown}");
            break;
        }
        assert!(tokio::time::Instant::now() < deadline, "{shown}");
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
}

#[tokio::test]
async fn licenses_is_local_plain_text_but_not_a_stdio_command() {
    let shown = run(&["--socket", "/dev/null", "--json", "licenses"], &[]).await;
    assert!(shown.starts_with("MIT License\n\nCopyright (c) 2026 Gjermund Garaba"));
    let (code, _, err) = run_status(&["--stdio", "licenses"], &[]).await;
    assert_eq!(code, 2);
    assert!(err.contains("--stdio takes no command"), "{err}");
}

#[tokio::test]
async fn the_guide_is_printed_without_a_server() {
    let dead = tempfile::tempdir().unwrap();
    let socket = dead.path().join("sock");
    let (code, shown, _) = run_status(
        &["--socket", socket.to_str().unwrap(), "skill", "show"],
        &[],
    )
    .await;
    assert_eq!(code, 0);
    let (code, flag, _) = run_status(&["--skill"], &[]).await;
    assert_eq!((code, &flag), (0, &shown));
    for needle in [
        "CLANKERMUX_SESSION",
        "CLANKERMUX_SOCKET",
        "--json",
        "| 3 |",
        "api describe",
    ] {
        assert!(shown.contains(needle), "{needle}");
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn create_wait_exits_with_the_child_code() {
    let server = start();
    let socket = server.socket.to_str().unwrap();
    let (code, out, err) = run_status(
        &[
            "--socket", socket, "create", "--wait", "--", "/bin/sh", "-c", "exit 5",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 5, "{err}");
    assert_eq!(out, "exited 5\n");
}

#[tokio::test(flavor = "multi_thread")]
async fn wait_exits_128_plus_the_signal_that_ended_the_child() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"], "on_exit": "keep"})).await;
    let waiting = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket, "wait", "-s", &session.id, "--wait-exit"])
        .output();
    let killer = async {
        tokio::time::sleep(Duration::from_millis(500)).await;
        conn.request("signal", json!({"session": session.id, "signal": "KILL"}))
            .await
            .unwrap();
    };
    let (output, ()) = tokio::join!(waiting, killer);
    let output = output.unwrap();
    assert_eq!(output.status.code(), Some(128 + 9), "{output:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn wait_times_out_with_124_and_send_waits_for_a_match() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let (code, out, _) = run_status(
        &[
            "--socket",
            socket,
            "wait",
            "-s",
            &session.id,
            "--match",
            "never",
            "--timeout",
            "200ms",
        ],
        &[],
    )
    .await;
    assert_eq!((code, out.as_str()), (124, "timeout at 0\n"));
    let (code, out, err) = run_status(
        &[
            "--socket",
            socket,
            "send",
            "-s",
            &session.id,
            "polo",
            "--enter",
            "--wait-match",
            "po+lo",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "matched \"polo\" at 0\n");
    let (code, out, err) = run_status(
        &[
            "--socket",
            socket,
            "--json",
            "send",
            "-s",
            &session.id,
            "--keys",
            "x",
            "enter",
            "--wait-match",
            "x",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let sent: Sent = serde_json::from_str(&out).unwrap();
    assert_eq!(sent.wait.unwrap().reason, WaitReason::Matched);
}

#[tokio::test(flavor = "multi_thread")]
async fn waits_for_nothing_are_usage_errors() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let (code, _, _) = run_status(&["--socket", socket, "wait", "-s", &session.id], &[]).await;
    assert_eq!(code, 2);
    let (code, _, _) = run_status(
        &[
            "--socket",
            socket,
            "send",
            "-s",
            &session.id,
            "x",
            "--timeout",
            "1s",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 2);
}

#[tokio::test(flavor = "multi_thread")]
async fn ctrl_c_cancels_a_wait_with_130() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let mut child = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket, "wait", "-s", &session.id, "--exit"])
        .env("RUST_LOG", "clankermux=debug")
        .kill_on_drop(true)
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut stderr = BufReader::new(child.stderr.take().unwrap());
    let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
    let mut lines = (&mut stderr).lines();
    loop {
        let line = tokio::time::timeout_at(deadline, lines.next_line())
            .await
            .expect("the wait installs its SIGINT listener")
            .unwrap()
            .expect("the CLI is still running");
        if line.contains("wait ready for SIGINT") {
            break;
        }
    }
    let pid = rustix::process::Pid::from_raw(i32::try_from(child.id().unwrap()).unwrap()).unwrap();
    rustix::process::kill_process(pid, rustix::process::Signal::INT).unwrap();
    let mut message = String::new();
    let (status, _) = tokio::time::timeout(Duration::from_secs(10), async {
        tokio::try_join!(child.wait(), stderr.read_to_string(&mut message))
    })
    .await
    .expect("the wait ends")
    .unwrap();
    assert_eq!(status.code(), Some(130));
    assert!(message.contains("cancelled"));
}

#[tokio::test(flavor = "multi_thread")]
async fn ack_marks_records_seen_and_list_shows_attention() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let data = base64::engine::general_purpose::STANDARD
        .encode("\x1b]7501;state=done:id=a\x1b\\\x1b]7501;state=error:id=b\x1b\\\n");
    conn.request("send", json!({"session": session.id, "data": data}))
        .await
        .unwrap();
    let attention = |s: &Session| s.attention.as_ref().map(|a| a.record.clone());
    wait_session(&conn, &session.id, |s| attention(s).as_deref() == Some("b")).await;
    let (code, out, _) = run_status(&["--socket", socket, "list"], &[]).await;
    assert_eq!(code, 0);
    assert!(out.contains(" error "), "{out}");

    let inside = [
        ("CLANKERMUX_SESSION", session.id.as_str()),
        ("CLANKERMUX_SOCKET", socket),
    ];
    let (code, _, err) = run_status(&["ack", "b"], &inside).await;
    assert_eq!(code, 0, "{err}");
    wait_session(&conn, &session.id, |s| attention(s).as_deref() == Some("a")).await;
    let (code, out, _) = run_status(
        &["--socket", socket, "--json", "ack", "-s", &session.id],
        &[],
    )
    .await;
    assert_eq!(code, 0);
    let acked: Acked = serde_json::from_str(&out).unwrap();
    assert_eq!(acked.record_ids, ["a"]);
    let (_, out, _) = run_status(&["--socket", socket, "inspect", "-s", &session.id], &[]).await;
    assert_eq!(out.matches("\"seen\": true").count(), 2, "{out}");
    let (_, out, _) = run_status(&["--socket", socket, "list"], &[]).await;
    assert!(!out.contains(" error ") && !out.contains(" done "), "{out}");
}

async fn first_event_line(socket: &str, args: &[&str]) -> (String, String) {
    use tokio::io::{AsyncBufReadExt, AsyncReadExt};
    let mut child = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket, "--json", "events"])
        .args(args)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let mut lines = tokio::io::BufReader::new(child.stdout.take().unwrap()).lines();
    let line = tokio::time::timeout(Duration::from_secs(10), lines.next_line())
        .await
        .expect("a line within 10 s")
        .unwrap()
        .unwrap();
    child.kill().await.unwrap();
    let mut err = String::new();
    child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut err)
        .await
        .unwrap();
    (line, err)
}

#[tokio::test(flavor = "multi_thread")]
async fn events_after_a_cursor_replay_with_their_seq() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();
    let session = create(&conn, json!({"argv": ["/bin/cat"], "label": "first"})).await;
    let (line, err) = first_event_line(socket, &["--after", "0"]).await;
    assert!(
        err.contains(&format!("incarnation {}", server.registry.incarnation)),
        "{err}"
    );
    let event: Numbered = serde_json::from_str(&line).unwrap();
    assert_eq!(event.seq, 1);
    assert!(matches!(event.event, Event::SessionCreated { session: s } if s.id == session.id));
    let (line, err) = first_event_line(socket, &["--after", "0", "--incarnation", "gone"]).await;
    assert_eq!(line, "[", "{err}");
    assert!(err.contains("are gone"), "{err}");
}

#[tokio::test(flavor = "multi_thread")]
async fn read_takes_a_format_and_a_scope_and_tail_follows() {
    let server = start();
    let socket = server.socket.to_str().unwrap();
    let conn = connect(&server).await;
    let session = create(
        &conn,
        json!({"argv": ["/bin/sh", "-c",
            "stty -echo; printf '$ \\033]133;C\\007\\033[1mbold\\033[0m\\n\\033]133;D;0\\007'; read x; printf '\\377'; read x; echo after"]}),
    )
    .await;
    wait_session(&conn, &session.id, |s| {
        s.command.is_some_and(|c| c.end.is_some())
    })
    .await;
    let id = session.id.as_str();
    let html = run(
        &["--socket", socket, "read", "-s", id, "--format", "html"],
        &[],
    )
    .await;
    assert!(
        html.starts_with("<div") && html.contains(">bold</div>"),
        "{html}"
    );
    let last = run(
        &[
            "--socket",
            socket,
            "read",
            "-s",
            id,
            "--scope",
            "last_command",
        ],
        &[],
    )
    .await;
    assert_eq!(last, "bold\n");
    let (code, _, stderr) = run_status(
        &[
            "--socket",
            socket,
            "read",
            "-s",
            id,
            "--scope",
            "history",
            "--scrollback",
            "1",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 1, "{stderr}");
    let (code, _, _) = run_status(
        &["--socket", socket, "read", "-s", id, "--format", "pdf"],
        &[],
    )
    .await;
    assert_eq!(code, 2);
    assert_eq!(
        run(&["--socket", socket, "tail", "-s", id], &[]).await,
        "$ bold\n"
    );

    let open = create(
        &conn,
        json!({"argv": ["/bin/sh", "-c", "printf 'abc\\033]0;never ends'; exec sleep 30"]}),
    )
    .await;
    wait_session(&conn, &open.id, |s| s.offset > 3).await;
    let tailed = tokio::time::timeout(
        Duration::from_secs(10),
        run(&["--socket", socket, "tail", "-s", &open.id], &[]),
    )
    .await
    .expect("tail ends");
    assert_eq!(tailed, "abc");

    let mut follow = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket, "tail", "-s", id, "--follow"])
        .stdout(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let stdout = follow.stdout.as_mut().unwrap();
    for expected in ["$ bold\n", "\u{fffd}"] {
        let mut bytes = vec![0; expected.len()];
        tokio::time::timeout(Duration::from_secs(10), stdout.read_exact(&mut bytes))
            .await
            .expect("follow prints available text before exit")
            .unwrap();
        assert_eq!(bytes, expected.as_bytes());
        conn.request("send", json!({"session": id, "data": "DQ=="}))
            .await
            .unwrap();
    }
    let output = tokio::time::timeout(Duration::from_secs(10), follow.wait_with_output())
        .await
        .expect("follow ends with the stream")
        .unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8(output.stdout).unwrap(), "after\n");
}

#[tokio::test(flavor = "multi_thread")]
async fn detach_and_resize_policy_from_the_command_line() {
    let server = start();
    let conn = connect(&server).await;
    let session = create(&conn, json!({"argv": ["/bin/cat"]})).await;
    let mut frames = conn
        .open(
            1,
            &Open {
                session: session.id.clone(),
                read_only: false,
                viewport: None,
                profile: None,
                resume: None,
            },
        )
        .unwrap();
    let attached = wait_session(&conn, &session.id, |s| s.attachments.len() == 1).await;
    let channel = attached.attachments[0].channel.to_string();
    let socket = server.socket.to_str().unwrap();
    let on = ["--socket", socket, "-s", &session.id];

    let (code, _, err) =
        run_status(&[&on[..], &["resize", "--policy", "fixed"]].concat(), &[]).await;
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        inspect(&conn, &session.id).await.size.policy,
        SizePolicy::Fixed
    );
    let (code, _, err) = run_status(
        &[
            "--socket", socket, "resize", "90x20", "--policy", "smallest",
        ],
        &[
            ("CLANKERMUX_SESSION", &session.id),
            ("CLANKERMUX_SOCKET", socket),
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let s = inspect(&conn, &session.id).await;
    assert_eq!(
        (s.size.policy, s.cols, s.rows),
        (SizePolicy::Smallest, 90, 20)
    );
    let (code, _, _) =
        run_status(&[&on[..], &["resize", "--policy", "widest"]].concat(), &[]).await;
    assert_eq!(code, 2);

    let (code, _, err) = run_status(&[&on[..], &["detach", "nine"]].concat(), &[]).await;
    assert_eq!(code, 2, "{err}");
    let (code, _, err) = run_status(
        &[&on[..], &["detach", &channel, "--reason", "mine now"]].concat(),
        &[],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let closed = loop {
        let frame = frames.recv().await.expect("CLOSED");
        if frame.header.frame_type == FrameType::Closed {
            break frame.json::<Closed>().unwrap();
        }
    };
    assert_eq!(
        closed,
        Closed {
            reason: ClosedReason::Detached,
            message: Some("mine now".into()),
        }
    );
    let (code, _, err) = run_status(&[&on[..], &["detach", &channel]].concat(), &[]).await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("no_such_attachment"), "{err}");
}

#[tokio::test(flavor = "multi_thread")]
async fn create_size_policy_from_the_command_line() {
    let server = start();
    let conn = connect(&server).await;
    let socket = server.socket.to_str().unwrap();

    let (code, out, err) = run_on(
        socket,
        &[
            "--json",
            "create",
            "--cols",
            "100",
            "--rows",
            "30",
            "--size-policy",
            "fixed",
            "--",
            "/bin/cat",
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let created: Session = serde_json::from_str(&out).unwrap();
    assert_eq!(
        (created.cols, created.rows, created.size.policy),
        (100, 30, SizePolicy::Fixed)
    );
    assert_eq!(
        inspect(&conn, &created.id).await.size.policy,
        SizePolicy::Fixed
    );

    let (code, out, err) = run_on(
        socket,
        &[
            "--json",
            "create",
            "--size-policy",
            "smallest",
            "--",
            "/bin/cat",
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let smallest: Session = serde_json::from_str(&out).unwrap();
    assert_eq!(smallest.size.policy, SizePolicy::Smallest);

    let (code, _, _) = run_on(
        socket,
        &["create", "--size-policy", "widest", "--", "/bin/cat"],
    )
    .await;
    assert_eq!(code, 2);
}

#[tokio::test(flavor = "multi_thread")]
async fn api_lists_and_describes_the_catalog() {
    let server = start();
    let socket = server.socket.to_str().unwrap();
    let catalog = proto::catalog::catalog(Some(&server.registry.config.version));

    let (code, listed, err) = run_on(socket, &["api", "list"]).await;
    assert_eq!(code, 0, "{err}");
    for method in &catalog.methods {
        assert!(
            listed.lines().any(
                |l| l.starts_with(&format!("{} ", method.name)) && l.ends_with(&method.summary)
            ),
            "{} in\n{listed}",
            method.name
        );
    }
    let (_, listed, _) = run_on(socket, &["--json", "api", "list"]).await;
    let listed: Vec<serde_json::Value> = serde_json::from_str(&listed).unwrap();
    let names: Vec<&str> = listed.iter().map(|m| m["name"].as_str().unwrap()).collect();
    let expected: Vec<&str> = catalog.methods.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(names, expected);
    assert_eq!(listed[0]["class"], "mutation");

    let (code, shown, _) = run_on(socket, &["api", "describe", "send"]).await;
    assert_eq!(code, 0);
    assert_eq!(
        shown,
        proto::render::method(&catalog.describe("send").unwrap())
    );
    let (_, shown, _) = run_on(socket, &["--json", "api", "describe", "send"]).await;
    let one: proto::catalog::Description = serde_json::from_str(&shown).unwrap();
    assert_eq!(one, catalog.describe("send").unwrap());
    let (code, _, err) = run_on(socket, &["api", "describe", "no_such_method"]).await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("invalid_request"), "{err}");
}

#[tokio::test(flavor = "multi_thread")]
async fn api_calls_print_the_result_as_sent() {
    let server = start();
    let socket = server.socket.to_str().unwrap();
    let (code, created, err) = run_on(
        socket,
        &[
            "api",
            "call",
            "create",
            r#"{"argv": ["/bin/cat"], "label": "raw"}"#,
        ],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let created: Session = serde_json::from_str(&created).unwrap();
    assert_eq!(created.label, "raw");
    let (code, page, _) = run_on(socket, &["api", "call", "list"]).await;
    assert_eq!(code, 0);
    let page: Page = serde_json::from_str(&page).unwrap();
    assert_eq!(page.sessions.len(), 1);
    let (code, _, err) = run_status(
        &["--socket", socket, "api", "call", "inspect", "{}"],
        &[
            ("CLANKERMUX_SESSION", &created.id),
            ("CLANKERMUX_SOCKET", socket),
        ],
    )
    .await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("invalid_request"), "{err}");
    let wait = format!(
        r#"{{"session": "{}", "until": {{"quiet_ms": 60000}}, "timeout_ms": 50}}"#,
        created.id
    );
    let (code, waited, err) =
        run_status(&["--socket", socket, "api", "call", "wait", &wait], &[]).await;
    assert_eq!(code, 0, "{err}");
    let waited: Waited = serde_json::from_str(&waited).unwrap();
    assert_eq!(waited.reason, WaitReason::Timeout);
    let mut piped = tokio::process::Command::new(env!("CARGO_BIN_EXE_clankermux"))
        .args(["--socket", socket, "api", "call", "inspect", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = piped.stdin.take().unwrap();
    stdin
        .write_all(format!(r#"{{"session": "{}"}}"#, created.id).as_bytes())
        .await
        .unwrap();
    drop(stdin);
    let output = piped.wait_with_output().await.unwrap();
    assert!(output.status.success());
    let inspected: Session = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(inspected.id, created.id);
}

#[tokio::test(flavor = "multi_thread")]
async fn api_failures_exit_with_the_cli_codes() {
    let server = start();
    let socket = server.socket.to_str().unwrap();
    let (code, out, err) = run_on(
        socket,
        &["api", "call", "inspect", r#"{"session": "nope"}"#],
    )
    .await;
    assert_eq!((code, out.as_str()), (3, ""), "{err}");
    assert!(err.contains("no_such_session"), "{err}");
    let (code, _, err) = run_on(socket, &["api", "call", "list", r#"{"extra": 1}"#]).await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("invalid_request"), "{err}");
    let (code, _, err) = run_on(socket, &["api", "call", "no_such_method", "{}"]).await;
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("unknown method no_such_method"), "{err}");
    let dead = tempfile::tempdir().unwrap();
    let dead = dead.path().join("sock");
    let (code, _, err) = run_status(
        &[
            "--socket",
            dead.to_str().unwrap(),
            "api",
            "call",
            "list",
            "{",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 2, "usage before connecting: {err}");
    let (code, _, _) = run_status(&["--socket", dead.to_str().unwrap(), "api", "list"], &[]).await;
    assert_eq!(code, 4);
}

#[tokio::test(flavor = "multi_thread")]
async fn the_server_reports_its_release() {
    let dir = tempfile::tempdir().unwrap();
    let _server = serve(dir.path());
    let conn = connect_when_up(dir.path()).await;
    assert_eq!(conn.welcome.server.version, env!("CARGO_PKG_VERSION"));
    let socket = dir.path().join("sock");
    let (code, shown, err) = run_status(
        &[
            "--socket",
            socket.to_str().unwrap(),
            "--json",
            "api",
            "describe",
            "describe",
        ],
        &[],
    )
    .await;
    assert_eq!(code, 0, "{err}");
    let one: proto::catalog::Description = serde_json::from_str(&shown).unwrap();
    assert_eq!(one.version, env!("CARGO_PKG_VERSION"));
}

#[tokio::test(flavor = "multi_thread")]
async fn serve_configures_ring_and_scrollback() {
    let small_dir = tempfile::tempdir().unwrap();
    let _small = serve_with(
        small_dir.path(),
        &["--ring", "64KiB", "--scrollback", "4096"],
    );
    let conn = connect_when_up(small_dir.path()).await;
    assert_eq!(conn.welcome.limits.ring, 64 * 1024);
    assert_eq!(conn.welcome.limits.scrollback, 4096);
    assert_eq!(conn.welcome.limits.max_frame, Limits::default().max_frame);

    let session = create(
        &conn,
        json!({
            "rows": 4,
            "argv": [
                "/bin/sh",
                "-c",
                "seq 1 6000 | sed 's/^/line-0000000000-/'; echo END; exec cat",
            ],
        }),
    )
    .await;
    let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
    let read: Read = loop {
        let read: Read = conn
            .call(
                "read",
                json!({"session": session.id, "scrollback": 100_000}),
            )
            .await
            .unwrap();
        if read.text.contains("END") {
            break read;
        }
        assert!(tokio::time::Instant::now() < deadline, "{read:?}");
        tokio::time::sleep(Duration::from_millis(20)).await;
    };
    let lines = read.text.lines().count();
    assert!(lines < 6000, "{lines} lines retained");
    assert!(read.text.contains("line-0000000000-6000\nEND"));

    let inspected = inspect(&conn, &session.id).await;
    let tail: Tail = conn
        .call("tail", json!({"session": session.id, "after": 0}))
        .await
        .unwrap();
    assert!(tail.truncated);
    assert!(tail.start_offset > 0);
    assert!(inspected.offset - tail.start_offset <= 64 * 1024);

    let large_dir = tempfile::tempdir().unwrap();
    let _large = serve_with(
        large_dir.path(),
        &["--ring", "16MiB", "--scrollback", "64M"],
    );
    let conn = connect_when_up(large_dir.path()).await;
    assert_eq!(conn.welcome.limits.ring, 16 * 1024 * 1024);
    assert_eq!(conn.welcome.limits.scrollback, 64 * 1024 * 1024);

    let bad_dir = tempfile::tempdir().unwrap();
    let sock = bad_dir.path().join("sock");
    let sock = sock.to_str().unwrap();
    for args in [
        &["serve", "--ring", "0"][..],
        &["serve", "--ring", "bogus"][..],
        &["serve", "--scrollback", "-1"][..],
        &["serve", "--scrollback", "1.5M"][..],
    ] {
        let (code, _, err) = run_on(sock, args).await;
        assert_eq!(code, 2, "{args:?}: {err}");
    }
}

async fn follow_chunk(conn: &Connection, session: &str, after: u64, max: u64) -> Progress {
    conn.call(
        "follow",
        json!({"session":session,"after":after,"max_bytes":max}),
    )
    .await
    .unwrap()
}

#[tokio::test(flavor = "multi_thread")]
async fn commands_share_follow_but_only_interactive_runs_have_a_screen() {
    let dir = tempfile::tempdir().unwrap();
    let logs = dir.path().join("logs");
    let args = ["--log-dir", logs.to_str().unwrap(), "--preserve-env"];
    let mut server = serve_with(dir.path(), &args);
    let conn = connect_when_up(dir.path()).await;
    let wizard: Started = conn
        .call("run", json!({
            "argv": ["/bin/sh", "-c", r#"printf 'Choice? '; read answer; printf 'Chose %s' "$answer""#],
            "interactive": true
        }))
        .await.unwrap();
    let pending = conn
        .begin(
            "follow",
            json!({"session":wizard.session,"after":0,"timeout_ms":30000}),
        )
        .unwrap();
    let plain: Started = conn
        .call("run", json!({
            "argv": ["/bin/sh", "-c", r#"if test -t 1 || read line; then exit 99; fi; printf '%s' "$VALUE"; printf '!' >/dev/stdout; printf '?' >&2; exit 7"#],
            "env": {"VALUE": "ready"}
        }))
        .await.unwrap();
    let result: Progress = conn
        .call(
            "follow",
            json!({"session":plain.session,"after":0,"timeout_ms":5000}),
        )
        .await
        .unwrap();
    assert_eq!(result.exit, Some(Exit::Code { code: 7 }));
    assert_eq!(std::fs::read(&plain.log).unwrap(), b"ready!?");
    assert_eq!(result.next_offset, 7);
    assert!(!result.incomplete);
    let suffix = follow_chunk(&conn, &plain.session, 5, 3).await;
    assert_eq!(
        (suffix.start_offset, suffix.next_offset, suffix.data),
        (5, 7, "IT8=".into())
    );
    let page: Page = conn.call("list", json!({})).await.unwrap();
    assert_eq!(page.sessions.len(), 1);
    assert_eq!(page.sessions[0].id, wizard.session);
    let cancelled: Cancelled = conn
        .call("cancel", json!({"id":pending.id()}))
        .await
        .unwrap();
    assert!(cancelled.cancelled);
    assert!(conn.finish(pending).await.is_err());
    let _: Waited = conn
        .call(
            "wait",
            json!({
                "session": wizard.session,
                "until": {"output": {"text": "Choice?"}},
                "after": {"offset": 0, "marker": 0},
                "timeout_ms": 5000
            }),
        )
        .await
        .unwrap();
    let ready: Progress = conn
        .call("follow", json!({"session":wizard.session,"after":0}))
        .await
        .unwrap();
    assert!(ready.exit.is_none());
    let _: Sent = conn
        .call("send", json!({"session":wizard.session,"text":"blue\n"}))
        .await
        .unwrap();
    let reply = json!({"session":wizard.session,"after":ready.next_offset,"timeout_ms":5000});
    let chosen: Progress = conn.call("follow", &reply).await.unwrap();
    assert_eq!(chosen.exit, Some(Exit::Code { code: 0 }));
    assert!(
        base64::engine::general_purpose::STANDARD
            .decode(&chosen.data)
            .unwrap()
            .ends_with(b"Chose blue")
    );
    server.kill().await.unwrap();
    let _restart = serve_with(dir.path(), &args);
    let conn = connect_when_up(dir.path()).await;
    let page: Page = conn.call("list", json!({})).await.unwrap();
    assert_eq!(page.sessions, []);
    let recovered: Progress = conn.call("follow", &reply).await.unwrap();
    assert_eq!(recovered, chosen);
    let last = follow_chunk(&conn, &plain.session, 0, 1).await;
    assert_eq!(
        (last.start_offset, last.next_offset, last.data),
        (6, 7, "Pw==".into())
    );
    std::fs::write(plain.log, b"rea").unwrap();
    let damaged: Progress = conn
        .call("follow", json!({"session":plain.session,"after":0}))
        .await
        .unwrap();
    assert_eq!(damaged.exit, result.exit);
    assert!(damaged.incomplete);
}

#[tokio::test(flavor = "multi_thread")]
async fn commands_reap_background_children_on_exit_and_stop() {
    let dir = tempfile::tempdir().unwrap();
    let _server = serve_with(dir.path(), &["--log-dir", dir.path().to_str().unwrap()]);
    let conn = connect_when_up(dir.path()).await;
    let mut runs = Vec::new();
    for (n, interactive, stop) in [
        (1, false, false),
        (2, false, true),
        (3, true, true),
        (4, true, false),
    ] {
        let marker = dir.path().join(format!("orphan-{n}"));
        let ready = dir.path().join(format!("ready-{n}"));
        let script = format!(
            "set -m; (trap '' HUP; touch ready-{n}; sleep 1; touch orphan-{n}) & while ! test -f ready-{n}; do sleep .01; done; {}",
            if stop { "wait" } else { "exit 3" }
        );
        let job: Started = conn
            .call(
                "run",
                json!({"argv":["/bin/bash","-c",script],"cwd":dir.path(),"interactive":interactive}),
            )
            .await
            .unwrap();
        if stop {
            tokio::time::timeout(Duration::from_secs(3), async {
                while !ready.exists() {
                    tokio::time::sleep(Duration::from_millis(5)).await;
                }
            })
            .await
            .unwrap();
            let _: Empty = conn
                .call("stop", json!({"session":job.session}))
                .await
                .unwrap();
        }
        let result: Progress = conn
            .call(
                "follow",
                json!({"session":job.session,"after":0,"timeout_ms":3000}),
            )
            .await
            .unwrap();
        if stop {
            assert!(matches!(result.exit, Some(Exit::Signal { .. })));
        } else {
            assert_eq!(result.exit, Some(Exit::Code { code: 3 }));
        }
        runs.push(marker);
    }
    tokio::time::sleep(Duration::from_millis(1200)).await;
    for marker in runs {
        assert!(!marker.exists(), "{marker:?}");
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn commands_report_exit_despite_an_open_descriptor_and_failed_publication() {
    let dir = tempfile::tempdir().unwrap();
    let _server = serve_with(
        dir.path(),
        &[
            "--log-dir",
            dir.path().to_str().unwrap(),
            "--remove-grace-ms",
            "0",
        ],
    );
    let conn = connect_when_up(dir.path()).await;
    for interactive in [false, true] {
        let script = "import os, subprocess, sys, time
while not os.path.exists('release'):
    time.sleep(.01)
subprocess.Popen([sys.executable,'-c','import time; time.sleep(3)'],start_new_session=True)
print('done')
sys.exit(9)";
        let job: Started = conn
            .call(
                "run",
                json!({
                    "argv":["python3","-c",script],
                    "interactive":interactive, "cwd":dir.path()
                }),
            )
            .await
            .unwrap();
        let marker = dir.path().join(format!("{}.exit", job.session));
        std::fs::create_dir(marker).unwrap();
        let release = dir.path().join("release");
        std::fs::write(&release, b"").unwrap();
        let query = json!({"session":job.session,"after":0,"timeout_ms":2000});
        let first: Progress = conn.call("follow", &query).await.unwrap();
        assert_eq!(first.exit, Some(Exit::Code { code: 9 }));
        assert!(first.unsaved, "{first:?}");
        // macOS drains and revokes the controlling terminal when the session leader exits.
        if !interactive || cfg!(target_os = "linux") {
            assert!(first.incomplete, "{first:?}");
        }
        assert!(
            base64::engine::general_purpose::STANDARD
                .decode(&first.data)
                .unwrap()
                .starts_with(b"done")
        );
        std::fs::remove_file(release).unwrap();
        tokio::time::timeout(Duration::from_secs(2), async {
            loop {
                let page: Page = conn.call("list", json!({})).await.unwrap();
                if page.sessions.is_empty() {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(5)).await;
            }
        })
        .await
        .unwrap();
        let later: Progress = conn.call("follow", &query).await.unwrap();
        assert_eq!(later, first);
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn log_survives_session_removal_and_protected_environment_wins() {
    let dir = tempfile::tempdir().unwrap();
    let logs = dir.path().join("logs");
    let _server = serve_with(
        dir.path(),
        &[
            "--log-dir",
            logs.to_str().unwrap(),
            "--preserve-env",
            "--remove-grace-ms",
            "200",
            "--ring",
            "64KiB",
        ],
    );
    let conn = connect_when_up(dir.path()).await;
    let err = conn
        .call::<_, Session>("create", json!({"cwd": dir.path().join("missing")}))
        .await
        .unwrap_err();
    assert!(matches!(err, client::Error::Server(e) if e.code == ErrorCode::InvalidRequest));
    assert_eq!(std::fs::read_dir(&logs).unwrap().count(), 0);

    let mut events = conn.events();
    conn.call::<_, Subscribed>("subscribe", json!({}))
        .await
        .unwrap();
    let session = create(&conn, json!({
        "argv":["/bin/sh","-c",r#"printf '%s:%s' "$XDG_STATE_HOME" "$CUSTOM"; head -c 70000 /dev/zero; printf 'A\007B'; exit 7"#],
        "env":{"XDG_STATE_HOME":"override", "CUSTOM":"fresh"},
        "on_exit":"remove"
    })).await;
    let waited: Waited = conn
        .call(
            "wait",
            json!({"session":session.id,"until":{"exited":true},"timeout_ms":10000}),
        )
        .await
        .unwrap();
    assert_eq!(waited.reason, WaitReason::Exited);
    let path = logs.join(&session.id);
    assert!(path.with_extension("exit").is_file());
    tokio::time::timeout(Duration::from_secs(10), async {
        loop {
            if let Event::SessionRemoved { id } = events.recv().await.unwrap().event
                && id == session.id
            {
                break;
            }
        }
    })
    .await
    .unwrap();
    let log = std::fs::read(path.with_extension("log")).unwrap();
    let expected = format!("{}/state:fresh", dir.path().display());
    assert!(log.starts_with(expected.as_bytes()));
    assert_eq!(log.len(), expected.len() + 70003);
    let params = json!({"session":session.id,"after":0,"max_bytes":3});
    let recorded: Recorded = conn.call("record", &params).await.unwrap();
    assert_eq!(recorded.exit, Exit::Code { code: 7 });
    assert_eq!(recorded.offset, log.len() as u64);
    assert_eq!(recorded.tail.text, "AB");
    assert_eq!(recorded.tail.start_offset, recorded.offset - 3);
    assert_eq!(recorded.tail.next_offset, recorded.offset);
    assert!(recorded.tail.truncated && recorded.tail.complete);

    std::fs::write(path.with_extension("log"), b"short").unwrap();
    let err = conn
        .call::<_, Recorded>("record", &params)
        .await
        .unwrap_err();
    assert!(matches!(err, client::Error::Server(e) if e.code == ErrorCode::Internal));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_short_log_is_never_published_as_complete() {
    let dir = tempfile::tempdir().unwrap();
    let _server = tokio::process::Command::new("/bin/sh")
        .args(["-c", r#"trap '' XFSZ && ulimit -f 1 && exec "$@""#, "limit"])
        .arg(env!("CARGO_BIN_EXE_clankermux"))
        .arg("--socket")
        .arg(dir.path().join("sock"))
        .args(["serve", "--log-dir"])
        .arg(dir.path())
        .env("XDG_STATE_HOME", dir.path().join("state"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let conn = connect_when_up(dir.path()).await;
    let mut events = conn.events();
    conn.call::<_, Subscribed>("subscribe", json!({}))
        .await
        .unwrap();
    let session = create(
        &conn,
        json!({
            "argv":["/bin/sh","-c","printf '%08000dDONE' 0"],
            "on_exit":"keep"
        }),
    )
    .await;
    let ended = tokio::time::timeout(Duration::from_secs(10), async {
        loop {
            if let Event::SessionExited { session } = events.recv().await.unwrap().event {
                break session;
            }
        }
    })
    .await
    .unwrap();
    assert_eq!(ended.offset, 8004);
    let path = dir.path().join(session.id);
    assert!(path.with_extension("log").metadata().unwrap().len() < ended.offset);
    assert!(!path.with_extension("exit").exists());
}

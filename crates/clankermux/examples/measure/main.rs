mod workloads;

use std::path::Path;
use std::time::{Duration, Instant};

use client::connection::hello;
use client::{Connection, Endpoint};
use proto::{Attached, FrameType, Limits, Open, Read, Session, Size, parse_output};
use rustix::time::{ClockId, clock_gettime};
use serde_json::json;
use testkit::connect_ws;
use tokio_rustls::TlsConnector;

const MIB: u64 = 1024 * 1024;
const ROW_BYTES: u16 = 80;

#[expect(
    clippy::cast_precision_loss,
    reason = "measured byte counts are below 2^53"
)]
fn bytes_to_mib(bytes: u64) -> f64 {
    bytes as f64 / MIB as f64
}

fn producer(bytes: u64) -> String {
    format!(
        "awk 'BEGIN {{ for (i = 0;; i++) printf \"%08d %s\\n\", i, \"{}\" }}' | head -c {bytes}",
        "x".repeat(usize::from(ROW_BYTES) - b"00000000 \n".len())
    )
}

struct Lab {
    server: testkit::Server,
    tcp: std::net::SocketAddr,
    wss: std::net::SocketAddr,
    connector: TlsConnector,
}

fn start(state: &Path) -> testkit::Server {
    testkit::Server::start_with_park(
        Limits::default(),
        state.into(),
        server::ParkTiming::default(),
    )
}

async fn lab(state: &Path) -> Lab {
    let server = start(state);
    let tcp = server.listen_tcp().await;
    let (wss, connector) = server.listen_wss(vec!["http://measure".into()]).await;
    Lab {
        server,
        tcp,
        wss,
        connector,
    }
}

impl Lab {
    async fn connect(&self, carrier: &str) -> Connection {
        let hello = hello("measure", Some(ghostty_vt::ENGINE));
        match carrier {
            "unix" => Connection::connect_unix(&self.server.socket, hello)
                .await
                .unwrap(),
            "tcp" => Endpoint::Tcp(self.tcp.to_string())
                .connect(hello)
                .await
                .unwrap(),
            "wss" => {
                let ws = connect_ws(self.wss, &self.connector, "/", Some("http://measure"))
                    .await
                    .unwrap();
                Connection::handshake(
                    testkit::WsStream::new(ws, Limits::default().max_frame),
                    hello,
                )
                .await
                .unwrap()
            }
            other => panic!("{other}"),
        }
    }
}

async fn create(conn: &Connection, script: &str) -> Session {
    conn.call(
        "create",
        json!({"argv": ["/bin/sh", "-c", script], "cols": 80, "rows": 24}),
    )
    .await
    .unwrap()
}

async fn kill(conn: &Connection, id: &str) {
    conn.call::<_, serde_json::Value>("signal", json!({"session": id, "signal": "KILL"}))
        .await
        .unwrap();
}

async fn wait_text(conn: &Connection, id: &str, needle: &str) {
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        let read: Read = conn.call("read", json!({"session": id})).await.unwrap();
        if read.text.contains(needle) {
            return;
        }
        assert!(Instant::now() < deadline, "{needle} never appeared");
        tokio::time::sleep(Duration::from_millis(20)).await;
    }
}

fn open(session: &str) -> Open {
    Open {
        session: session.into(),
        read_only: false,
        viewport: Some(Size {
            cols: 80,
            rows: 24,
            cell_width: None,
            cell_height: None,
        }),
        profile: None,
        resume: None,
    }
}

async fn bootstrap(conn: &Connection, session: &str) -> (Duration, u64) {
    let started = Instant::now();
    let mut rx = conn.open(1, &open(session)).unwrap();
    let mut size = 0;
    let mut received = 0;
    loop {
        let frame = rx.recv().await.expect("a frame");
        match frame.header.frame_type {
            FrameType::Attached => {
                let attached: Attached = frame.json().unwrap();
                size = attached.snapshot_bytes.unwrap_or(0);
            }
            FrameType::Snapshot => received += frame.payload.len() as u64,
            FrameType::SnapshotEnd => break,
            FrameType::Error => panic!("{}", String::from_utf8_lossy(&frame.payload)),
            _ => {}
        }
    }
    let elapsed = started.elapsed();
    assert!(size > 0);
    assert_eq!(received, size);
    conn.send(FrameType::Close, 1, &[]).unwrap();
    while let Some(frame) = rx.recv().await {
        if frame.header.frame_type == FrameType::Closed {
            break;
        }
    }
    (elapsed, size)
}

async fn read_latency(conn: &Connection, session: &str, status: &str) {
    for scope in ["screen", "history"] {
        let mut samples = Vec::new();
        for i in 0..103 {
            let started = Instant::now();
            let read: Read = conn
                .call("read", json!({"session": session, "scope": scope}))
                .await
                .unwrap();
            let ms = started.elapsed().as_secs_f64() * 1000.0;
            assert!(read.text.contains("READY-MARK"));
            if i >= 3 {
                samples.push(ms);
            }
        }
        samples.sort_by(f64::total_cmp);
        let median = samples[49].midpoint(samples[50]);
        println!(
            "| {status} | {scope} | {median:.2} | {:.2} | {:.2} |",
            samples[94], samples[98]
        );
    }
}

async fn throughput(lab: &Lab, carrier: &str, bytes: u64) -> Option<f64> {
    let conn = lab.connect(carrier).await;
    let session = create(
        &conn,
        &format!(
            "read -r go; {}; echo; echo DONE-MARK; exec cat",
            producer(bytes)
        ),
    )
    .await;
    let mut rx = conn.open(1, &open(&session.id)).unwrap();
    loop {
        let frame = rx.recv().await.expect("a frame");
        if frame.header.frame_type == FrameType::SnapshotEnd {
            break;
        }
    }
    conn.send(FrameType::Input, 1, b"go\n").unwrap();
    let trailer = b"\r\nDONE-MARK\r\n";
    let expected = bytes + bytes / u64::from(ROW_BYTES) + (b"go\r\n".len() + trailer.len()) as u64;
    let mut started = None;
    let mut received = 0u64;
    let mut tail: Vec<u8> = Vec::new();
    loop {
        let frame = rx.recv().await.expect("a frame");
        match frame.header.frame_type {
            FrameType::Output => {
                let (offset, data) = parse_output(&frame.payload).unwrap();
                started.get_or_insert_with(Instant::now);
                assert_eq!(offset, received);
                received += data.len() as u64;
                tail.extend(data);
                let keep = tail.len().saturating_sub(trailer.len());
                tail.drain(..keep);
                if received >= expected
                    || tail.ends_with(b"DONE-MARK\r\n")
                    || tail.ends_with(b"DONE-MARK\n")
                {
                    break;
                }
            }
            FrameType::Gap => {
                kill(&conn, &session.id).await;
                return None;
            }
            FrameType::Error => panic!("{}", String::from_utf8_lossy(&frame.payload)),
            _ => {}
        }
    }
    let elapsed = started.unwrap().elapsed();
    kill(&conn, &session.id).await;
    assert_eq!(received, expected);
    assert!(tail.ends_with(trailer));
    Some(bytes_to_mib(received) / elapsed.as_secs_f64())
}

fn stdout(program: &str, args: &[&str]) -> std::io::Result<String> {
    std::process::Command::new(program)
        .args(args)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn rss_mib() -> f64 {
    stdout("ps", &["-o", "rss=", "-p", &std::process::id().to_string()])
        .unwrap()
        .parse::<f64>()
        .expect("ps reports RSS in KiB")
        / 1024.0
}

fn cpu_time() -> Duration {
    clock_gettime(ClockId::ProcessCPUTime).try_into().unwrap()
}

fn dir_size(path: &Path) -> u64 {
    std::fs::read_dir(path).map_or(0, |entries| {
        entries
            .flatten()
            .map(|e| {
                let path = e.path();
                if path.is_dir() {
                    dir_size(&path)
                } else {
                    e.metadata().map_or(0, |m| m.len())
                }
            })
            .sum()
    })
}

async fn idle_cost(control: &Connection) {
    println!("## Idle cost\n");
    println!("| Idle sessions | RSS | CPU over 10 s |");
    println!("| --- | --- | --- |");
    tokio::time::sleep(Duration::from_secs(1)).await;
    let base = rss_mib();
    println!("| 0 | {base:.1} MiB | |");
    let mut ids = Vec::new();
    for target in [1usize, 10, 50] {
        while ids.len() < target {
            let session: Session = control
                .call("create", json!({"cols": 80, "rows": 24}))
                .await
                .unwrap();
            ids.push(session.id);
        }
        tokio::time::sleep(Duration::from_secs(1)).await;
        let cpu_before = cpu_time();
        let started = Instant::now();
        tokio::time::sleep(Duration::from_secs(10)).await;
        let cpu = cpu_time()
            .checked_sub(cpu_before)
            .unwrap()
            .div_duration_f64(started.elapsed())
            * 100.0;
        println!("| {target} | {:.1} MiB | {cpu:.1}% |", rss_mib());
    }
    workloads::catalog(control).await;
    for id in ids {
        kill(control, &id).await;
    }
}

#[tokio::main]
async fn main() {
    tokio::time::timeout(Duration::from_secs(300), measure())
        .await
        .expect("native measurements timed out");
}

async fn measure() {
    let state = tempfile::tempdir().unwrap();
    let lab = lab(state.path()).await;
    let commit = stdout("git", &["rev-parse", "--short", "HEAD"]).unwrap_or_default();
    println!("# Measurements\n");
    println!(
        "Commit `{commit}`, {} {}, {}, `cargo run --release -p clankermux --example measure`.\n",
        std::env::consts::OS,
        std::env::consts::ARCH,
        stdout("date", &["+%Y-%m-%d"]).unwrap_or_default()
    );
    println!("Default limits; the server in-process; clients in the same process over loopback.\n");

    let control = lab.connect("unix").await;
    idle_cost(&control).await;
    println!("\n## Bootstrap\n");
    println!("| Scrollback written | Rows retained | Snapshot bytes | OPEN to SNAPSHOT_END |");
    println!("| --- | --- | --- | --- |");
    let mut big = None;
    for mib in [0u64, 1, 4, 10] {
        let session = create(
            &control,
            &format!("{}; echo; echo READY-MARK; exec cat", producer(mib * MIB)),
        )
        .await;
        wait_text(&control, &session.id, "READY-MARK").await;
        let conn = lab.connect("unix").await;
        let (elapsed, size) = bootstrap(&conn, &session.id).await;
        let rows = match &lab
            .server
            .registry
            .get(&session.id)
            .unwrap()
            .lock()
            .unwrap()
            .body
        {
            server::session::Body::Live(live) => live.term.scrollback_rows().unwrap(),
            server::session::Body::Parked(_) => 0,
        };
        println!(
            "| {mib} MiB | {rows} | {:.2} MiB | {:.0} ms |",
            bytes_to_mib(size),
            elapsed.as_secs_f64() * 1000.0
        );
        if mib == 10 {
            big = Some(session.id);
        } else {
            kill(&control, &session.id).await;
        }
    }

    println!("\n## Park\n");
    let big = big.unwrap();
    let shared = lab.server.registry.get(&big).unwrap();
    let started = Instant::now();
    lab.server.registry.park(&shared).await;
    let elapsed = started.elapsed();
    let size = dir_size(&state.path().join("sessions").join(&big));
    println!(
        "A session with 10 MiB of scrollback parks in {:.0} ms into {:.2} MiB of files.\n",
        elapsed.as_secs_f64() * 1000.0,
        bytes_to_mib(size)
    );
    drop(shared);

    println!("## Stream throughput\n");
    println!("64 MiB of 80-column lines from the PTY to one attached client.\n");
    println!("| Carrier | MiB/s |");
    println!("| --- | --- |");
    for carrier in ["unix", "tcp", "wss"] {
        match throughput(&lab, carrier, 64 * MIB).await {
            Some(rate) => println!("| {carrier} | {rate:.0} |"),
            None => println!("| {carrier} | GAP |"),
        }
    }

    workloads::markers(&lab.server, &control).await;
    let mut logs = Vec::new();
    for style in ["plain", "ANSI + UTF-8"] {
        logs.push((style, workloads::logs(&control, style).await));
    }
    println!("\n## Read latency\n");
    println!("100 reads over a warm Unix connection after three warmups, in milliseconds.\n");
    println!("| Session | Scope | p50 | p95 | p99 |");
    println!("| --- | --- | --- | --- | --- |");
    read_latency(&control, &big, "live").await;
    lab.server.registry.stop().await;
    drop(control);
    drop(lab);
    let restored = start(state.path());
    let conn =
        Connection::connect_unix(&restored.socket, hello("measure", Some(ghostty_vt::ENGINE)))
            .await
            .unwrap();
    read_latency(&conn, &big, "restored").await;

    for (style, id) in logs {
        workloads::restored(&conn, &id, style).await;
    }
}

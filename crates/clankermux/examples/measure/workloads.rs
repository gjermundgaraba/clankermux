use std::hint::black_box;
use std::time::{Duration, Instant};

use client::Connection;
use proto::{Page, Read, Sent, Session, Tail, Viewport, WaitReason, Waited};
use serde_json::json;

use super::{bootstrap, create, kill, open};

pub async fn markers(server: &testkit::Server, conn: &Connection) {
    let id = create(conn, "exec cat").await.id;
    let shared = server.registry.get(&id).unwrap();
    println!(
        "\n## Marker lookup\n\nMedian ns per markers_after + seq_at pair, seven batches of 100,000.\n"
    );
    {
        let mut session = shared.lock().unwrap();
        let mut size = open(&id).viewport.unwrap();
        for n in [0_u64, 4, 64, 1024] {
            for _ in session.live_mut().unwrap().stream.latest_seq()..n {
                session.output(b"twenty bytes per row");
                size.cols = if size.cols == 80 { 81 } else { 80 };
                assert!(session.apply_report(
                    Viewport {
                        size,
                        intent: None,
                        profile: None
                    },
                    server::session::Source::Resize
                ));
            }
            let stream = &session.live_mut().unwrap().stream;
            assert_eq!(stream.markers_after(0).count() as u64, n);
            let mut batches = [Duration::ZERO; 7];
            for batch in &mut batches {
                let start = Instant::now();
                for i in 0..100_000 {
                    black_box(
                        black_box(stream)
                            .markers_after(black_box(n.saturating_sub(i % 2)))
                            .next(),
                    );
                    black_box(black_box(stream).seq_at(black_box(i * 67 % (stream.offset() + 1))));
                }
                *batch = start.elapsed();
            }
            batches.sort_unstable();
            println!(
                "- {n} markers: {:.2} ns",
                batches[3].as_secs_f64() * 1e9 / 100_000.0
            );
        }
    }
    kill(conn, &id).await;
}

async fn series(name: &str, n: usize, mut run: impl AsyncFnMut(usize) -> Duration) {
    let first = run(0).await;
    let mut samples = Vec::with_capacity(n);
    for i in 1..=n {
        samples.push(run(i).await);
    }
    samples.sort_unstable();
    let ms = |t: Duration| t.as_secs_f64() * 1000.0;
    let median = ms(samples[(n - 1) / 2]).midpoint(ms(samples[n / 2]));
    println!(
        "| {name} | {n} | {:.3} | {median:.3} | {:.3} |",
        ms(first),
        ms(samples[(95 * n).div_ceil(100) - 1])
    );
}

fn header(title: &str) {
    println!("\n## {title} over Unix (ms)\n\n| Operation | Repeats | First | p50 | p95 |");
    println!("| --- | --- | --- | --- | --- |");
}

pub async fn catalog(conn: &Connection) {
    header("Control");
    series("describe", 150, async |_| {
        let start = Instant::now();
        let catalog: serde_json::Value = conn.call("describe", json!({})).await.unwrap();
        let elapsed = start.elapsed();
        assert_eq!(catalog["protocol"], proto::VERSION);
        elapsed
    })
    .await;
    series("list first 32 of 50 sessions", 500, async |_| {
        let start = Instant::now();
        let page: Page = conn.call("list", json!({})).await.unwrap();
        let elapsed = start.elapsed();
        assert_eq!(page.sessions.len(), 32);
        elapsed
    })
    .await;
}

pub async fn logs(conn: &Connection, style: &str) -> String {
    let line = if style == "plain" {
        "0".repeat(76)
    } else {
        format!(
            "\x1b[32mINFO pkg/path/src/read.rs:540 ✓ {}\x1b[0m",
            "0".repeat(33)
        )
    };
    assert_eq!(line.len(), 76);
    let script = format!(
        "stty raw -echo; printf '\\033]133;C\\007'; awk 'BEGIN {{for(i=0;i<10000;i++) printf \"%s\\r\\n\", \"{line}\"}}'; printf 'READY-MARK\\033]133;D;0\\007'; exec cat"
    );
    let id = create(conn, &script).await.id;
    search(conn, &id, &json!({"text": "READY-MARK"})).await;
    header(&format!("{style} log, 10,000 lines"));
    inspect_and_search(conn, &id).await;
    for (scope, format, count) in [
        ("history", "html", 10),
        ("history", "vt", 20),
        ("last_command", "text", 24),
        ("history", "text", 36),
        ("screen", "text", 100),
        ("viewer", "snapshot", 30),
    ] {
        let name = format!("{scope} {format}");
        series(&name, count, async |_| {
            read(conn, &id, scope, format, "READY-MARK").await
        })
        .await;
    }
    for (scope, format) in [
        ("viewer", "snapshot"),
        ("history", "html"),
        ("history", "vt"),
        ("history", "text"),
        ("screen", "text"),
    ] {
        series(&format!("{scope} {format} after output"), 12, async |i| {
            let mark = format!("change-{scope}-{format}-{i:04}");
            let sent: Sent = conn
                .call(
                    "send",
                    json!({
                        "session": id,
                        "text": format!("\r\n{mark}"),
                        "wait": {"until": {"output": {"text": mark}}, "timeout_ms": 3000}
                    }),
                )
                .await
                .unwrap();
            assert_eq!(sent.wait.unwrap().reason, WaitReason::Matched);
            read(conn, &id, scope, format, &mark).await
        })
        .await;
    }
    id
}

async fn search(conn: &Connection, id: &str, pattern: &serde_json::Value) -> Duration {
    let start = Instant::now();
    let result: Waited = conn
        .call(
            "wait",
            json!({
                "session": id,
                "after": {"offset": 0, "marker": 0},
                "until": {"output": pattern},
                "timeout_ms": 10_000
            }),
        )
        .await
        .unwrap();
    let elapsed = start.elapsed();
    assert_eq!(result.reason, WaitReason::Matched);
    elapsed
}

async fn inspect_and_search(conn: &Connection, id: &str) {
    series("inspect", 200, async |_| {
        let start = Instant::now();
        let session: Session = conn.call("inspect", json!({"session": id})).await.unwrap();
        let elapsed = start.elapsed();
        assert_eq!(session.id, id);
        assert_eq!(session.offset, 780_028);
        elapsed
    })
    .await;
    for (name, pattern) in [
        ("literal", json!({"text":"READY-MARK"})),
        ("regex", json!({"regex":"READY-[A-Z]+"})),
    ] {
        series(name, 50, async |_| search(conn, id, &pattern).await).await;
    }
    for full in [false, true] {
        let mut args = json!({"session":id, "after":0});
        if full {
            args["max_bytes"] = json!(900_000);
        }
        series(
            if full { "tail full" } else { "tail page" },
            60,
            async |_| {
                let start = Instant::now();
                let result: Tail = conn.call("tail", &args).await.unwrap();
                let elapsed = start.elapsed();
                assert!(!result.truncated && !result.text.is_empty());
                assert_eq!(result.complete, full);
                assert_eq!(result.text.contains("READY-MARK"), full);
                elapsed
            },
        )
        .await;
    }
}

async fn read(conn: &Connection, id: &str, scope: &str, format: &str, mark: &str) -> Duration {
    if scope == "viewer" {
        return bootstrap(conn, id).await.0;
    }
    let start = Instant::now();
    let result: Read = conn
        .call(
            "read",
            json!({"session":id, "scope":scope, "format":format}),
        )
        .await
        .unwrap();
    let elapsed = start.elapsed();
    if result.truncated {
        assert_eq!(format, "html", "{scope} {format} truncated");
        assert!(result.text.len() > 900_000);
    }
    assert!(
        result.text.contains(mark),
        "{scope} {format} missing {mark}"
    );
    elapsed
}

pub async fn restored(conn: &Connection, id: &str, style: &str) {
    header(&format!("Restored {style} log"));
    for (scope, n) in [("screen", 100), ("history", 28)] {
        series(scope, n, async |_| {
            read(conn, id, scope, "text", "change-screen-text-0012").await
        })
        .await;
    }
}

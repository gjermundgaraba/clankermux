use proto::*;
use serde_json::json;
use testkit::*;
use tokio::io::AsyncWriteExt;

#[tokio::test(flavor = "multi_thread")]
async fn max_frame_bounds_every_frame() {
    const MAX: usize = 16 * 1024;
    let server = start(Limits {
        max_frame: MAX as u64,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let mut padded = br#"{"id": 1, "method": "list", "params": {"after": ""#.to_vec();
    padded.resize(MAX - 3, b'x');
    padded.extend(br#""}}"#);
    c.stream
        .write_all(&encode_frame(FrameType::Request, 0, &padded))
        .await
        .unwrap();
    let (_, body) = c.recv_json().await;
    assert_eq!(body["id"], 1);
    assert_eq!(
        c.err(&"a".repeat(MAX - 44), json!({})).await,
        ErrorCode::InvalidRequest
    );
    c.ok("list", json!({})).await;
    let _ = c
        .stream
        .write_all(&encode_frame(FrameType::Request, 0, &vec![b' '; MAX + 1]))
        .await;
    let (header, body) = c.recv_json().await;
    assert_eq!(header.channel, 0);
    assert_eq!(body["code"], "protocol_error");
    assert!(body.get("id").is_none(), "a connection error has no id");
    assert!(c.recv().await.is_none());

    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "seq 1 3000; echo END; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "END").await;
    c.open(1, json!({"session": session.id})).await;
    let mut snapshot = 0;
    loop {
        let (header, _) = c.recv_on(1).await;
        assert!(header.length as usize <= MAX, "{header:?}");
        if header.frame_type == FrameType::Snapshot {
            snapshot += header.length as usize;
        }
        if header.frame_type == FrameType::SnapshotEnd {
            break;
        }
    }
    assert!(snapshot > MAX, "a real snapshot spans frames");
}

#[tokio::test(flavor = "multi_thread")]
async fn scrollback_bounds_the_history() {
    let server = start(Limits {
        scrollback: 4096,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c
        .create(json!({"rows": 4, "argv": ["/bin/sh", "-c", "seq 1 2000 | sed 's/^/line-/'; echo END; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "END").await;
    let read = c.read(&session.id, 100_000).await;
    let lines = read.text.lines().count();
    assert!(lines < 2000, "{lines} lines retained");
    assert!(
        read.text.contains("line-2000\nEND"),
        "the newest history stays"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn label_and_text_are_bounded_everywhere() {
    let server = start(Limits {
        label: 8,
        text: 48,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let long = "a".repeat(49);
    assert_eq!(
        c.err("create", json!({"label": "123456789"})).await,
        ErrorCode::LimitExceeded
    );
    assert_eq!(
        c.err("create", json!({"cwd": format!("/tmp/{long}")}))
            .await,
        ErrorCode::LimitExceeded
    );
    let big_arg = "a".repeat(60);
    let big_argv = vec!["/bin/sh".into(), "-c".into(), ":".into(), big_arg];
    let created = c.create(json!({"argv": big_argv, "cwd": "/tmp"})).await;
    assert_eq!(created.argv, big_argv);
    let session = c
        .create(json!({"label": "12345678", "argv": ["/bin/cat"], "cwd": "/tmp"}))
        .await;
    let title = "0123456789abcdef".repeat(4);
    let pwd = format!("/{}", "p".repeat(63));
    c.ok(
        "send",
        json!({"session": session.id, "data": b64(format!("\x1b]2;{title}\x07\x1b]7;file://host{pwd}\x07titled\n"))}),
    )
    .await;
    assert_eq!(
        c.err(
            "label",
            json!({"session": session.id, "label": "123456789"})
        )
        .await,
        ErrorCode::LimitExceeded
    );
    let mut echoed = false;
    for _ in 0..1000 {
        if c.read(&session.id, 0).await.text.matches("titled").count() == 2 {
            echoed = true;
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(10)).await;
    }
    assert!(echoed, "cat never wrote the line back");
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.title, title[..48], "title truncated to text");
    assert_eq!(inspected.pwd, pwd[..48], "pwd truncated to text");
}

#[tokio::test(flavor = "multi_thread")]
async fn markers_bound_what_a_resume_can_find() {
    let server = start(Limits {
        markers: 2,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let incarnation = server.registry.incarnation.clone();
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;
    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 80, "rows": 24}}),
    )
    .await;
    let boot = c.bootstrap(1).await;
    let first = boot.attached.marker;
    for rows in [10, 11, 12] {
        c.ok(
            "resize",
            json!({"session": session.id, "cols": 80, "rows": rows}),
        )
        .await;
        c.expect_resized(1).await;
    }
    c.send(FrameType::Close, 1, &[]).await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.marker, first + 3);
    c.open(
        2,
        json!({"session": session.id, "viewport": {"cols": 80, "rows": 12},
        "resume": {"incarnation": incarnation, "offset": inspected.offset, "marker": first}}),
    )
    .await;
    assert!(
        c.bootstrap(2).await.attached.snapshot_bytes.is_some(),
        "marker no longer retained"
    );
    c.send(FrameType::Close, 2, &[]).await;
    assert_eq!(c.expect_closed(2).await, ClosedReason::Closed);
    c.open(
        3,
        json!({"session": session.id, "viewport": {"cols": 80, "rows": 12},
        "resume": {"incarnation": incarnation, "offset": inspected.offset, "marker": first + 1}}),
    )
    .await;
    assert_eq!(
        c.attached(3).await.snapshot_bytes,
        None,
        "within the retained markers"
    );
}

fn worst(len: usize) -> String {
    "\"".repeat(len)
}

fn worst_text(len: usize) -> String {
    "\u{1}".repeat(len)
}

#[test]
fn default_limits_keep_the_largest_replies_under_max_frame() {
    let limits = Limits::default();
    let record = StatusRecord {
        id: worst(128),
        state: proto::ProgramState::Blocked,
        kind: Some("permission".into()),
        app: Some(worst(32)),
        title: Some(worst(192)),
        msg: Some(worst(2048)),
        progress: Some(100),
        updated_at: "2026-10-18T16:00:00.123456789Z".into(),
        seen: Some(false),
    };
    let attention = Attention {
        state: proto::ProgramState::Blocked,
        kind: Some("permission".into()),
        app: Some(worst(32)),
        msg: Some(worst(2048)),
        record: worst(128),
    };
    let attachment = AttachmentInfo {
        channel: u64::MAX,
        client: Peer {
            name: worst(32),
            version: worst(32),
        },
        read_only: false,
        viewport: Some(Cells {
            cols: u16::MAX,
            rows: u16::MAX,
        }),
        since: "2026-10-18T16:00:00.123456789Z".into(),
        last_input: Some("2026-10-18T16:00:00.123456789Z".into()),
    };
    let session = |records: bool| Session {
        id: "a8098c1a-f86e-11da-bd1a-00112444be1e".into(),
        label: worst_text(proto::cap(limits.label)),
        status: Status::Running,
        argv: vec![worst_text(proto::cap(limits.control_body) / 6)],
        cwd: worst_text(proto::cap(limits.text)),
        pid: Some(u32::MAX),
        cols: u16::MAX,
        rows: u16::MAX,
        title: worst_text(proto::cap(limits.text)),
        pwd: worst_text(proto::cap(limits.text)),
        on_exit: OnExit::Remove,
        created_at: "2026-10-18T16:00:00.123456789Z".into(),
        exited_at: Some("2026-10-18T16:00:00.123456789Z".into()),
        exit: Some(Exit::Signal {
            signal: "SIGKILL".into(),
        }),
        offset: u64::MAX,
        marker: u64::MAX,
        attachments: vec![attachment.clone(); proto::cap(limits.attachments)],
        command: Some(Command {
            start: u64::MAX,
            output: Some(u64::MAX),
            end: Some(u64::MAX),
            exit: Some(i32::MIN),
        }),
        program_status: records.then(|| vec![record.clone(); proto::cap(limits.records)]),
        attention: Some(attention.clone()),
        size: SizeInfo {
            policy: SizePolicy::Smallest,
            owner: Some(u64::MAX),
        },
    };
    let reply = |result: serde_json::Value| {
        serde_json::to_vec(&Reply {
            id: i64::MAX,
            result,
        })
        .unwrap()
        .len() as u64
    };
    let inspect = reply(serde_json::to_value(session(true)).unwrap());
    assert!(
        inspect <= limits.max_frame,
        "inspect reply of {inspect} bytes"
    );
    let one = reply(
        serde_json::to_value(Page {
            sessions: vec![session(false)],
            next: Some("a8098c1a-f86e-11da-bd1a-00112444be1e".into()),
        })
        .unwrap(),
    );
    assert!(one * 2 <= limits.max_frame, "one session of {one} bytes");
}

#[tokio::test(flavor = "multi_thread")]
async fn read_replies_stay_under_max_frame() {
    let server = start(Limits::default());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c",
            "awk 'BEGIN { for (i = 0; i < 16000; i++) printf \"%08d %s\\n\", i, \"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\" }'; echo END; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "END").await;
    let reply = c
        .ok(
            "read",
            json!({"session": session.id, "scrollback": 100_000}),
        )
        .await;
    let read: Read = serde_json::from_value(reply.clone()).unwrap();
    assert!(read.text.ends_with("END\n"), "the newest lines stay");
    assert!(
        read.text.lines().count() > 12000,
        "most of the history stays"
    );
    let encoded = serde_json::to_vec(&json!({"id": 1, "result": reply})).unwrap();
    assert!(encoded.len() as u64 <= Limits::default().max_frame);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_page_is_cut_to_max_frame() {
    let server = start(Limits {
        page: 100,
        ..Limits::default()
    });
    let mut c = client(&server).await;
    let label = "\u{1}".repeat(proto::cap(Limits::default().label));
    let arg = "\u{1}".repeat(2000);
    let mut ids = std::collections::BTreeSet::new();
    for _ in 0..100 {
        let session = c
            .create(json!({"label": label, "argv": ["/bin/sh", "-c", ":", arg]}))
            .await;
        ids.insert(session.id);
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut after = None;
    let mut pages = 0;
    loop {
        let reply = c.ok("list", json!({"after": after})).await;
        let page: Page = serde_json::from_value(reply.clone()).unwrap();
        pages += 1;
        let encoded = serde_json::to_vec(&json!({"id": 1, "result": reply})).unwrap();
        assert!(encoded.len() as u64 <= Limits::default().max_frame);
        assert!(page.sessions.len() < 100, "cut below the page limit");
        for s in &page.sessions {
            assert!(seen.insert(s.id.clone()), "a session listed twice");
        }
        assert_eq!(
            page.next.as_deref(),
            (seen.len() < 100).then(|| page.sessions.last().unwrap().id.as_str())
        );
        match page.next {
            Some(next) => after = Some(next),
            None => break,
        }
    }
    assert_eq!(seen, ids);
    assert!(pages >= 2);
    let reply = c.ok("subscribe", json!({})).await;
    let page: Page = serde_json::from_value(reply.clone()).unwrap();
    let encoded = serde_json::to_vec(&json!({"id": 1, "result": reply})).unwrap();
    assert!(encoded.len() as u64 <= Limits::default().max_frame);
    assert!(page.sessions.len() < 100);
    assert_eq!(
        page.next.as_deref(),
        Some(page.sessions.last().unwrap().id.as_str())
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn continuation_bounds_a_snapshot_until_the_sequence_ends() {
    let server = start(Limits {
        continuation: 4096,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c",
            "printf 'up\\033]2;'; head -c 6000 /dev/zero | tr '\\0' a; exec cat"]}))
        .await;
    inspect_until(&mut c, &session.id, |s| s.offset >= 6000).await;
    c.open(1, json!({"session": session.id})).await;
    assert_eq!(c.expect_error(1).await, ErrorCode::LimitExceeded);
    c.wait_attachments(&session.id, 0).await;
    c.ok(
        "send",
        json!({"session": session.id, "data": b64("\x07done\n")}),
    )
    .await;
    wait_text(&mut c, &session.id, "done").await;
    c.open(1, json!({"session": session.id})).await;
    c.bootstrap(1).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn argv_accepts_payloads_above_text_up_to_control_body() {
    let limits = Limits::default();
    let server = start(limits);
    let mut c = client(&server).await;

    let mut script = String::new();
    for i in 0..80 {
        use std::fmt::Write as _;
        let _ = writeln!(script, "# line {i:02} {}", "x".repeat(40));
    }
    script.push_str("echo LARGE_ARGV_OK\nexec cat\n");
    assert!(script.len() > proto::cap(limits.text));
    let session = c.create(json!({"argv": ["/bin/sh", "-c", script]})).await;
    wait_text(&mut c, &session.id, "LARGE_ARGV_OK").await;
    assert_eq!(c.inspect(&session.id).await.argv[2], script);

    let big_arg = "a".repeat(proto::cap(limits.control_body) - 1024);
    let large = c
        .create(json!({"argv": ["/bin/sh", "-c", "echo BIG_OK; exec cat", "--", big_arg]}))
        .await;
    wait_text(&mut c, &large.id, "BIG_OK").await;
    assert_eq!(c.inspect(&large.id).await.argv[4], big_arg);

    let oversized = serde_json::to_vec(&json!({
        "id": 999,
        "method": "create",
        "params": {"argv": ["/bin/sh", "-c", "a".repeat(proto::cap(limits.control_body))]},
    }))
    .unwrap();
    assert!(oversized.len() > proto::cap(limits.control_body));
    let _ = c
        .stream
        .write_all(&encode_frame(FrameType::Request, 0, &oversized))
        .await;
    let (header, body) = c.recv_json().await;
    assert_eq!(header.channel, 0);
    assert_eq!(body["code"], "protocol_error");
    assert!(c.recv().await.is_none());
}

#[tokio::test(flavor = "multi_thread")]
async fn pages_with_large_argv_stay_under_max_frame() {
    let limits = Limits::default();
    let server = start(limits);
    let mut c = client(&server).await;
    let payload = "a".repeat(50 * 1024);
    let count = 25;
    assert!(count < proto::cap(limits.page));
    let mut ids = std::collections::BTreeSet::new();
    for _ in 0..count {
        let session = c
            .create(json!({"argv": ["/bin/sh", "-c", ":", payload]}))
            .await;
        ids.insert(session.id);
    }

    let mut seen = std::collections::BTreeSet::new();
    let mut after = None;
    let mut pages = 0;
    loop {
        let reply = c.ok("list", json!({"after": after})).await;
        let page: Page = serde_json::from_value(reply.clone()).unwrap();
        pages += 1;
        let encoded = serde_json::to_vec(&json!({"id": 1, "result": reply})).unwrap();
        assert!(encoded.len() as u64 <= limits.max_frame);
        assert!(page.sessions.len() < count);
        for s in &page.sessions {
            assert_eq!(s.argv[3].len(), payload.len());
            assert!(seen.insert(s.id.clone()));
        }
        match page.next {
            Some(next) => after = Some(next),
            None => break,
        }
    }
    assert_eq!(seen, ids);
    assert!(pages >= 2);

    let reply = c.ok("subscribe", json!({})).await;
    let page: Page = serde_json::from_value(reply.clone()).unwrap();
    let encoded = serde_json::to_vec(&json!({"id": 1, "result": reply})).unwrap();
    assert!(encoded.len() as u64 <= limits.max_frame);
    assert!(page.sessions.len() < count);
    assert_eq!(
        page.next.as_deref(),
        Some(page.sessions.last().unwrap().id.as_str())
    );
}

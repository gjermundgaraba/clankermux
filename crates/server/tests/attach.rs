use std::time::Duration;

use ghostty_vt::snapshot;
use proto::*;
use serde_json::json;
use testkit::*;
use tokio::io::AsyncWriteExt;

#[tokio::test(flavor = "multi_thread")]
async fn snapshot_bootstrap_then_stream_then_close() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/cat"], "cols": 20, "rows": 5}))
        .await;
    c.ok("send", json!({"session": session.id, "data": b64("one\n")}))
        .await;
    let read = wait_text(&mut c, &session.id, "one\none").await;

    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 20, "rows": 5}}),
    )
    .await;
    let boot = c.bootstrap(1).await;
    assert_eq!(boot.attached.offset, read.offset);
    assert_eq!(boot.attached.marker, 0);
    assert_eq!((boot.attached.cols, boot.attached.rows), (20, 5));
    assert_eq!(boot.attached.session.attachments.len(), 1);
    assert!(boot.stream.is_empty(), "no stream frames while idle");
    assert_eq!(boot.text(), "one\none");
    let mut decoder = snapshot::Decoder::new().unwrap();
    decoder.push(&boot.ready);
    assert!(decoder.ready_available());
    assert_eq!(decoder.ready().unwrap().cols(), 20);

    c.send(FrameType::Input, 1, b"two\n").await;
    let (offset, bytes) = c.output_until(1, b"two\r\ntwo\r\n").await;
    assert_eq!(offset, boot.attached.offset);
    assert_eq!(bytes, b"two\r\ntwo\r\n");

    c.send(FrameType::Close, 1, b"").await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.attachments, []);
    c.open(1, json!({"session": session.id})).await;
    let boot = c.bootstrap(1).await;
    assert_eq!(boot.attached.offset, offset + bytes.len() as u64);
    assert_eq!(boot.text(), "one\none\ntwo\ntwo");
}

#[tokio::test(flavor = "multi_thread")]
async fn open_checks_in_order() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let welcome_incarnation = {
        let mut probe = Client::connect(&server).await;
        probe.hello().await.incarnation
    };
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;

    c.open(2, json!({"session": "nope"})).await;
    assert_eq!(c.expect_error(2).await, ErrorCode::NoSuchSession);

    c.open(3, json!({"session": session.id})).await;
    c.bootstrap(3).await;
    c.open(3, json!({"session": "nope"})).await;
    assert_eq!(
        c.expect_error(3).await,
        ErrorCode::ChannelInUse,
        "checked before the session"
    );
    c.wait_attachments(&session.id, 0).await;

    c.open(3, json!({"session": session.id})).await;
    c.bootstrap(3).await;
    let mut both = encode_frame(FrameType::Close, 3, b"");
    both.extend(encode_frame(
        FrameType::Open,
        3,
        &serde_json::to_vec(&json!({"session": session.id})).unwrap(),
    ));
    c.stream.write_all(&both).await.unwrap();
    assert_eq!(c.expect_closed(3).await, ClosedReason::Closed);
    let (header, payload) = c.recv_on(3).await;
    match header.frame_type {
        FrameType::Error => {
            let error: ErrorMessage = serde_json::from_slice(&payload).unwrap();
            assert_eq!(error.code, ErrorCode::ChannelInUse);
        }
        FrameType::Attached => {
            let attached = serde_json::from_slice(&payload).unwrap();
            let boot = c.ready_after(3, attached).await;
            c.bootstrap_rest(3, boot).await;
            c.send(FrameType::Close, 3, b"").await;
            assert_eq!(c.expect_closed(3).await, ClosedReason::Closed);
        }
        other => panic!("{other:?} after CLOSED"),
    }
    c.wait_attachments(&session.id, 0).await;

    c.send(FrameType::Open, 4, b"{bad").await;
    assert_eq!(c.expect_error(4).await, ErrorCode::InvalidRequest);
    c.open(
        4,
        json!({"session": session.id, "viewport": {"cols": 0, "rows": 5}}),
    )
    .await;
    assert_eq!(c.expect_error(4).await, ErrorCode::InvalidRequest);

    c.open(
        5,
        json!({"session": session.id, "viewport": {"cols": 130, "rows": 35},
               "resume": {"incarnation": welcome_incarnation, "offset": 0, "marker": 1}}),
    )
    .await;
    assert_eq!(c.expect_error(5).await, ErrorCode::InvalidRequest);
    let unchanged = c.inspect(&session.id).await;
    assert_eq!(
        (unchanged.cols, unchanged.rows, unchanged.marker),
        (80, 24, 0)
    );
    assert_eq!(unchanged.attachments, []);

    let mut no_engine = Client::connect(&server).await;
    no_engine.hello_with(None).await;
    no_engine.open(1, json!({"session": "nope"})).await;
    assert_eq!(
        no_engine.expect_error(1).await,
        ErrorCode::NoSuchSession,
        "checked before the engine"
    );
    no_engine.open(1, json!({"session": session.id})).await;
    assert_eq!(no_engine.expect_error(1).await, ErrorCode::EngineMismatch);

    let mut other = Client::connect(&server).await;
    other.hello_with(Some("ghostty-vt@0.0.0")).await;
    other.open(1, json!({"session": session.id})).await;
    assert_eq!(other.expect_error(1).await, ErrorCode::EngineMismatch);
}

#[tokio::test(flavor = "multi_thread")]
async fn resume_when_retained_else_snapshot() {
    let server = start(Limits {
        ring: 64,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let incarnation = {
        let mut probe = Client::connect(&server).await;
        probe.hello().await.incarnation
    };
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;
    c.open(1, json!({"session": session.id})).await;
    let boot = c.bootstrap(1).await;
    c.send(FrameType::Input, 1, b"a\n").await;
    let (offset, bytes) = c.output_until(1, b"a\r\na\r\n").await;
    assert_eq!(offset, boot.attached.offset);
    let cursor = offset + bytes.len() as u64;
    c.send(FrameType::Close, 1, b"").await;
    c.expect_closed(1).await;

    c.ok(
        "resize",
        json!({"session": session.id, "cols": 30, "rows": 8}),
    )
    .await;
    c.open(
        1,
        json!({"session": session.id, "resume": {"incarnation": incarnation, "offset": cursor, "marker": 0}}),
    )
    .await;
    let attached = c.attached(1).await;
    assert_eq!(attached.snapshot_bytes, None);
    assert_eq!((attached.offset, attached.marker), (cursor, 0));
    assert_eq!((attached.cols, attached.rows), (30, 8));
    assert_eq!(
        c.expect_resized(1).await,
        Resized {
            seq: 1,
            offset: cursor,
            cols: 30,
            rows: 8
        }
    );
    c.send(FrameType::Input, 1, b"b\n").await;
    let (offset, _) = c.output_until(1, b"b\r\nb\r\n").await;
    assert_eq!(offset, cursor, "the stream continues from the cursor");
    c.send(FrameType::Close, 1, b"").await;
    c.expect_closed(1).await;

    c.open(
        1,
        json!({"session": session.id, "resume": {"incarnation": "other", "offset": cursor, "marker": 99}}),
    )
    .await;
    c.bootstrap(1).await;
    c.send(FrameType::Close, 1, b"").await;
    c.expect_closed(1).await;

    c.ok(
        "send",
        json!({"session": session.id, "data": b64("x".repeat(100))}),
    )
    .await;
    wait_text(&mut c, &session.id, &"x".repeat(100)).await;
    c.open(
        1,
        json!({"session": session.id, "resume": {"incarnation": incarnation, "offset": 0, "marker": 1}}),
    )
    .await;
    c.bootstrap(1).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn viewport_reports_coalesce_and_mark_the_stream() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/cat"], "cols": 20, "rows": 5}))
        .await;

    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 30, "rows": 8}}),
    )
    .await;
    let boot = c.bootstrap(1).await;
    assert_eq!((boot.attached.cols, boot.attached.rows), (30, 8));
    assert_eq!(
        boot.attached.marker, 1,
        "OPEN's viewport applied before the snapshot"
    );
    assert_eq!(boot.terminal().cols(), 30);

    c.send_json(
        FrameType::Viewport,
        1,
        &json!({"cols": 40, "rows": 10, "cell_width": 9, "cell_height": 18}),
    )
    .await;
    c.send_json(FrameType::Viewport, 1, &json!({"cols": 30, "rows": 8}))
        .await;
    tokio::time::sleep(Duration::from_millis(80)).await;
    let inspected = c.inspect(&session.id).await;
    assert_eq!(
        (inspected.cols, inspected.marker),
        (30, 1),
        "latest report wins"
    );

    c.send_json(FrameType::Viewport, 1, &json!({"cols": 50, "rows": 12}))
        .await;
    assert_eq!(
        c.expect_resized(1).await,
        Resized {
            seq: 2,
            offset: boot.attached.offset,
            cols: 50,
            rows: 12
        }
    );

    c.send_json(FrameType::Viewport, 1, &json!({"cols": 45, "rows": 11}))
        .await;
    c.ok(
        "resize",
        json!({"session": session.id, "cols": 60, "rows": 15}),
    )
    .await;
    let resized = c.expect_resized(1).await;
    assert_eq!((resized.seq, resized.cols), (3, 60));
    tokio::time::sleep(Duration::from_millis(80)).await;
    let inspected = c.inspect(&session.id).await;
    assert_eq!((inspected.cols, inspected.marker), (60, 3));

    c.open(
        2,
        json!({"session": session.id, "read_only": true, "viewport": {"cols": 1, "rows": 1}}),
    )
    .await;
    let boot = c.bootstrap(2).await;
    assert_eq!(boot.attached.cols, 60, "a read-only viewport is ignored");
    c.send(FrameType::Input, 2, b"x").await;
    assert_eq!(c.expect_error(2).await, ErrorCode::ReadOnly);
    c.send_json(FrameType::Viewport, 2, &json!({"cols": 1, "rows": 1}))
        .await;
    assert_eq!(c.expect_error(2).await, ErrorCode::ReadOnly);
    c.send(FrameType::Viewport, 2, b"{bad").await;
    assert_eq!(
        c.expect_error(2).await,
        ErrorCode::InvalidRequest,
        "a malformed VIEWPORT ends the attachment"
    );
    c.wait_attachments(&session.id, 1).await;
    c.send(FrameType::Close, 2, b"").await;

    c.send_json(FrameType::Viewport, 1, &json!({"cols": 0, "rows": 1}))
        .await;
    assert_eq!(c.expect_error(1).await, ErrorCode::InvalidRequest);
    c.wait_attachments(&session.id, 0).await;
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.cols, 60);
}

#[tokio::test(flavor = "multi_thread")]
async fn exit_ends_the_stream_and_removal_closes() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let mut events = client(&server).await;
    events.ok("subscribe", json!({})).await;

    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "read go; echo bye; exit 3"]}))
        .await;
    c.open(1, json!({"session": session.id})).await;
    let boot = c.bootstrap(1).await;
    c.send(FrameType::Input, 1, b"go\n").await;
    let (offset, bytes) = c.output_until(1, b"bye\r\n").await;
    assert_eq!(offset, boot.attached.offset);
    let (header, payload) = c.recv_on(1).await;
    assert_eq!(header.frame_type, FrameType::Exited);
    let exited: Exited = serde_json::from_slice(&payload).unwrap();
    assert_eq!(exited.seq, 1);
    assert_eq!(exited.offset, offset + bytes.len() as u64);
    assert_eq!(exited.exit, Exit::Code { code: 3 });
    c.send(FrameType::Input, 1, b"x").await;
    assert_eq!(c.expect_error(1).await, ErrorCode::NotRunning);
    assert_eq!(
        c.expect_closed(1).await,
        ClosedReason::Removed,
        "on_exit remove after the grace"
    );
    events.wait_exit(&session.id).await;
    assert!(matches!(events.event().await, Event::SessionRemoved { id } if id == session.id));

    let server = start(Limits {
        remove_grace: 60_000,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let mut events = client(&server).await;
    events.ok("subscribe", json!({})).await;
    let kept = c
        .create(json!({"argv": ["/bin/sh", "-c", "exit 0"], "on_exit": "keep"}))
        .await;
    events.wait_exit(&kept.id).await;
    c.open(2, json!({"session": kept.id})).await;
    let boot = c.bootstrap(2).await;
    assert_eq!(boot.attached.session.status, Status::Exited);
    assert_eq!(
        boot.attached.marker, 1,
        "the snapshot reflects the exit; no EXITED frame"
    );
    assert_eq!(boot.stream, []);
    events.ok("remove", json!({"session": kept.id})).await;
    assert_eq!(
        c.expect_closed(2).await,
        ClosedReason::Removed,
        "finished attachments close at once"
    );
    loop {
        if let Event::SessionRemoved { id } = events.event().await {
            assert_eq!(id, kept.id);
            break;
        }
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn gap_when_the_client_falls_behind() {
    const RING: u64 = 1536 * 1024;
    const BURST: usize = 1_050_000;
    let logs = tempfile::tempdir().unwrap();
    let server = Server::start_with_log(
        Limits {
            ring: RING,
            remove_grace: 60_000,
            ..fast_limits()
        },
        Some(logs.path().to_owned()),
    );
    let mut c = client(&server).await;
    let mut fast = client(&server).await;
    let mut events = client(&server).await;
    events.ok("subscribe", json!({})).await;
    let script = format!(
        "for byte in x y z; do read go; head -c {BURST} /dev/zero | tr '\\0' \"$byte\"; echo; done; \
         echo FINAL; exit 37"
    );
    let job: Started = serde_json::from_value(
        c.ok(
            "run",
            json!({
                "argv": ["/bin/sh", "-c", script],
                "interactive": true
            }),
        )
        .await,
    )
    .unwrap();
    let open = json!({"session": job.session, "read_only": true});
    c.open(1, open.clone()).await;
    let boot = c.bootstrap(1).await;
    assert_eq!(boot.stream, []);
    fast.open(1, open).await;
    assert_eq!(fast.bootstrap(1).await.attached.offset, 0);
    let mut expected = Vec::new();
    let mut received = 0;
    for byte in b"xyz" {
        events
            .ok("send", json!({"session": job.session, "text": "go\n"}))
            .await;
        expected.extend_from_slice(b"go\r\n");
        expected.extend(std::iter::repeat_n(*byte, BURST));
        expected.extend_from_slice(b"\r\n");
        if *byte == b'z' {
            expected.extend_from_slice(b"FINAL\r\n");
        }
        while received < expected.len() {
            let (header, payload) = fast.recv_on(1).await;
            assert_eq!(header.frame_type, FrameType::Output);
            let (offset, data) = parse_output(&payload).unwrap();
            assert_eq!(offset, received as u64);
            assert!(
                expected[received..].starts_with(data),
                "corrupt output at {offset}"
            );
            received += data.len();
        }
    }
    let exited = events.wait_exit(&job.session).await;
    assert_eq!(exited.offset, expected.len() as u64);
    assert_eq!(exited.exit, Some(Exit::Code { code: 37 }));
    check_command_output(&mut events, &job, &exited, &expected, RING).await;
    let mut delivered = 0u64;
    let gap = loop {
        let (header, payload) = c.recv_on(1).await;
        match header.frame_type {
            FrameType::Output => {
                let (offset, data) = parse_output(&payload).unwrap();
                assert_eq!(offset, boot.attached.offset + delivered);
                delivered += data.len() as u64;
            }
            FrameType::Gap => break serde_json::from_slice::<Gap>(&payload).unwrap(),
            other => panic!("{other:?}"),
        }
    };
    assert!(delivered < BURST as u64);
    assert_eq!(gap.from, boot.attached.offset + delivered);
    let again = c.bootstrap(1).await;
    assert_eq!(gap.to, again.attached.offset);
    assert_eq!(again.attached.offset, exited.offset);
    assert_eq!(again.attached.session.status, Status::Exited);
    assert_eq!(again.attached.session.exit, exited.exit);
    assert!(again.text().ends_with("FINAL"));
    assert!(again.stream.is_empty(), "the snapshot reflects the exit");
}

async fn check_command_output(
    events: &mut Client,
    job: &Started,
    exited: &Session,
    expected: &[u8],
    ring: u64,
) {
    let progress: Progress = serde_json::from_value(
        events
            .ok(
                "follow",
                json!({
                    "session":job.session, "after":0, "timeout_ms":5000
                }),
            )
            .await,
    )
    .unwrap();
    assert_eq!(progress.exit, exited.exit);
    assert!(!progress.incomplete);
    assert_eq!(progress.next_offset, exited.offset);
    assert_eq!(progress.start_offset, exited.offset - TAIL_MAX_BYTES);
    assert_eq!(progress.data, b64(&expected[cap(progress.start_offset)..]));
    let log = std::fs::read(&job.log).unwrap();
    assert!(log == expected);
    let tail = events
        .ok("tail", json!({"session": job.session, "after": 0}))
        .await;
    assert_eq!(tail["truncated"], true);
    assert_eq!(tail["start_offset"], exited.offset - ring);
}

#[tokio::test(flavor = "multi_thread")]
async fn gap_during_a_bootstrap_retries_once_then_too_slow() {
    let server = start(Limits {
        ring: 16 * 1024,
        max_frame: 16 * 1024,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let mut ctl = client(&server).await;
    ctl.ok("subscribe", json!({})).await;
    let script = "head -c 600000 /dev/urandom | base64; echo FIRST-DONE; \
                  read go; head -c 100000 /dev/zero | tr '\\0' y; echo SECOND-DONE; \
                  read go; head -c 100000 /dev/zero | tr '\\0' y";
    let session = ctl
        .create(
            json!({"argv": ["/bin/sh", "-c", script], "on_exit": "keep", "cols": 20, "rows": 5}),
        )
        .await;
    wait_text(&mut ctl, &session.id, "FIRST-DONE").await;
    let go = json!({"session": session.id, "data": b64("go\n")});

    c.open(1, json!({"session": session.id})).await;
    let first = c.bootstrap_ready(1).await;
    ctl.ok("send", go.clone()).await;
    wait_text(&mut ctl, &session.id, "SECOND-DONE").await;
    let mut delivered = 0u64;
    let gap = loop {
        let (header, payload) = c.recv_on(1).await;
        match header.frame_type {
            FrameType::Snapshot => {}
            FrameType::Output => delivered += parse_output(&payload).unwrap().1.len() as u64,
            FrameType::Gap => break serde_json::from_slice::<Gap>(&payload).unwrap(),
            other => panic!("{other:?}"),
        }
    };
    assert_eq!(gap.from, first.attached.offset + delivered);
    let second = c.bootstrap_ready(1).await;
    assert_eq!(gap.to, second.attached.offset);
    assert!(second.attached.offset > first.attached.offset);

    ctl.ok("send", go).await;
    ctl.wait_exit(&session.id).await;
    loop {
        let (header, payload) = c.recv_on(1).await;
        match header.frame_type {
            FrameType::Snapshot | FrameType::Output => {}
            FrameType::Error => {
                let error: ErrorMessage = serde_json::from_slice(&payload).unwrap();
                assert_eq!(error.code, ErrorCode::TooSlow);
                break;
            }
            other => panic!("{other:?}"),
        }
    }
    ctl.wait_attachments(&session.id, 0).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn input_overflow_keeps_the_attachment() {
    let server = start(Limits {
        input_queue: 16,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c.create(json!({"argv": ["/bin/sleep", "5"]})).await;
    c.open(1, json!({"session": session.id})).await;
    c.bootstrap(1).await;
    c.send(FrameType::Input, 1, &[b'x'; 32]).await;
    assert_eq!(c.expect_error(1).await, ErrorCode::InputOverflow);
    c.send(FrameType::Close, 1, b"").await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
}

#[tokio::test(flavor = "multi_thread")]
async fn queries_are_answered_from_the_latest_profile_and_cell_size() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "stty raw -echo; echo READY; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "READY").await;
    c.open(
        1,
        json!({
            "session": session.id,
            "viewport": {"cols": 80, "rows": 24, "cell_width": 8, "cell_height": 16},
            "profile": {"scheme": "dark", "bg": "#102030", "fg": "#ffffff", "cursor": "#ff0000"},
        }),
    )
    .await;
    c.bootstrap(1).await;

    c.send(FrameType::Input, 1, b"\x1b[>0q").await;
    c.output_until(1, b"\x1bP>|clankermux test\x1b\\").await;
    c.send(FrameType::Input, 1, b"\x1bP+q544E\x1b\\").await;
    c.output_until(1, b"\x1bP1+r544E=787465726D2D67686F73747479\x1b\\")
        .await;
    c.send(FrameType::Input, 1, b"\x1b[?996n").await;
    c.output_until(1, b"\x1b[?997;1n").await;
    c.send(FrameType::Input, 1, b"\x1b]10;?\x1b\\").await;
    c.output_until(1, b"\x1b]10;rgb:ffff/ffff/ffff\x1b\\").await;
    c.send(FrameType::Input, 1, b"\x1b]11;?\x1b\\").await;
    c.output_until(1, b"\x1b]11;rgb:1010/2020/3030\x1b\\").await;
    c.send(FrameType::Input, 1, b"\x1b]12;?\x1b\\").await;
    c.output_until(1, b"\x1b]12;rgb:ffff/0000/0000\x1b\\").await;
    c.send(FrameType::Input, 1, b"\x1b[16t").await;
    c.output_until(1, b"\x1b[6;16;8t").await;
    c.send(FrameType::Input, 1, b"\x1b[?2031h\x1b[?996n").await;
    c.output_until(1, b"\x1b[?997;1n").await;

    let mut other = client(&server).await;
    other
        .open(
            7,
            json!({"session": session.id, "profile": {"scheme": "light"}}),
        )
        .await;
    other.bootstrap(7).await;
    c.output_until(1, b"\x1b[?997;2n").await;
    c.send(FrameType::Input, 1, b"\x1b[?996n").await;
    c.output_until(1, b"\x1b[?997;2n").await;
    c.send(FrameType::Input, 1, b"\x1b[16t").await;
    c.output_until(1, b"\x1b[6;16;8t").await;

    c.send_json(
        FrameType::Viewport,
        1,
        &json!({"cols": 81, "rows": 24, "cell_width": 9, "cell_height": 18}),
    )
    .await;
    c.send_json(FrameType::Viewport, 1, &json!({"cols": 82, "rows": 24}))
        .await;
    while c.expect_resized(1).await.cols != 82 {}
    c.send(FrameType::Input, 1, b"\x1b[16t").await;
    c.output_until(1, b"\x1b[6;18;9t").await;

    other
        .send_json(
            FrameType::Viewport,
            7,
            &json!({"cols": 82, "rows": 24, "profile": {"bg": "#000000"}}),
        )
        .await;
    c.output_until(1, b"\x1b[?997;1n").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn bootstrap_history_gets_a_turn_under_continuous_live_output() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sleep", "60"], "cols": 80, "rows": 24}))
        .await;
    let shared = server.registry.get(&session.id).unwrap();
    {
        let mut s = shared.lock().unwrap();
        s.output(
            &[b"1234567890".repeat(8), b"\r\n".to_vec()]
                .concat()
                .repeat(14000),
        );
    }
    c.open(1, json!({"session": session.id})).await;
    let attached = c.attached(1).await;
    let declared = usize::try_from(attached.snapshot_bytes.unwrap()).unwrap();
    assert!(declared > 1024 * 1024);
    {
        let mut s = shared.lock().unwrap();
        s.apply_report(
            Viewport {
                size: Size {
                    cols: 81,
                    rows: 25,
                    cell_width: None,
                    cell_height: None,
                },
                intent: None,
                profile: None,
            },
            server::session::Source::Resize,
        );
        s.output(&vec![b'x'; 3 * 1024 * 1024]);
    }
    let mut bytes = Vec::new();
    let mut output = 0;
    let mut resized = false;
    loop {
        let (header, payload) = c.recv_on(1).await;
        match header.frame_type {
            FrameType::Snapshot => bytes.extend_from_slice(&payload),
            FrameType::SnapshotReady => {}
            FrameType::Resized => {
                let marker: Resized = serde_json::from_slice(&payload).unwrap();
                assert_eq!(
                    (marker.seq, marker.offset),
                    (attached.marker + 1, attached.offset)
                );
                assert_eq!(output, 0);
                resized = true;
            }
            FrameType::Output => {
                assert!(resized);
                let (offset, data) = parse_output(&payload).unwrap();
                assert_eq!(offset, attached.offset + output as u64);
                output += data.len();
                shared.lock().unwrap().output(data);
                assert!(
                    output <= declared + 64 * 1024,
                    "history starved after {output} live bytes"
                );
            }
            FrameType::SnapshotEnd => break,
            other => panic!("unexpected {other:?}"),
        }
    }
    assert!(resized && output > 0);
    assert_eq!(bytes.len(), declared);
    let restored = snapshot::decode(bytes.as_slice()).unwrap();
    assert_eq!(
        (restored.cols(), restored.rows()),
        (80, 24),
        "snapshot precedes the resize"
    );
    c.send(FrameType::Close, 1, b"").await;
    loop {
        if c.recv_on(1).await.0.frame_type == FrameType::Closed {
            break;
        }
    }
}

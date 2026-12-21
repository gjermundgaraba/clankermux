use std::path::{Path, PathBuf};
use std::time::Duration;

use proto::*;
use serde_json::json;
use testkit::*;

fn mode(path: &Path) -> u32 {
    std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(path).unwrap().permissions()) & 0o777
}

fn spacing(parked: &[PathBuf]) -> Vec<u64> {
    let ms: Vec<u64> = parked
        .iter()
        .map(|p| p.file_name().unwrap().to_str().unwrap().parse().unwrap())
        .collect();
    ms.windows(2).map(|w| w[1] - w[0]).collect()
}

async fn tick(
    c: &mut Client,
    state: &Path,
    id: &str,
    every: Duration,
    max: Duration,
    want: usize,
) -> (Vec<PathBuf>, Duration) {
    let mut parked = Vec::new();
    let mut longest = Duration::ZERO;
    let start = tokio::time::Instant::now();
    let mut previous = start;
    for tick in 0.. {
        c.ok(
            "send",
            json!({"session": id, "data": b64(format!("tick-{tick}\n"))}),
        )
        .await;
        let now = tokio::time::Instant::now();
        longest = longest.max(now - previous);
        previous = now;
        if let Some(newest) = generations(state, id).pop()
            && parked.last() != Some(&newest)
        {
            parked.push(newest);
        }
        if parked.len() == want || now - start > max {
            break;
        }
        tokio::time::sleep(every).await;
    }
    (parked, longest)
}

#[tokio::test(flavor = "multi_thread")]
async fn a_change_parks_once_quiet_and_while_busy() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let server =
        Server::start_with_park(fast_limits(), state.clone(), prompt_parks(400, 200, 1000));
    let mut c = client(&server).await;

    let quiet = c
        .create(json!({"argv": ["/bin/sh", "-c", "exec cat"]}))
        .await;
    c.ok(
        "send",
        json!({"session": quiet.id, "data": b64("typed-line\n")}),
    )
    .await;
    wait_parked_text(&state, &quiet.id, "typed-line").await;

    let busy = c
        .create(json!({"argv": ["/bin/sh", "-c", "exec cat"]}))
        .await;
    let (parked, longest) = tick(
        &mut c,
        &state,
        &busy.id,
        Duration::from_millis(50),
        Duration::from_secs(10),
        3,
    )
    .await;
    if longest >= Duration::from_millis(400) {
        eprintln!("skipped: {longest:?} between two writes");
        return;
    }
    assert_eq!(parked.len(), 3, "{parked:?}");
    assert!(
        spacing(&parked).iter().all(|ms| *ms >= 900),
        "{:?}",
        spacing(&parked)
    );
    assert_eq!(c.inspect(&busy.id).await.status, Status::Running);
}

#[tokio::test(flavor = "multi_thread")]
async fn bursts_park_no_more_often_than_the_gap() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let server =
        Server::start_with_park(fast_limits(), state.clone(), prompt_parks(100, 800, 5000));
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "exec cat"]}))
        .await;
    let (parked, _) = tick(
        &mut c,
        &state,
        &session.id,
        Duration::from_millis(250),
        Duration::from_millis(2500),
        usize::MAX,
    )
    .await;
    assert!(parked.len() >= 2, "{parked:?}");
    assert!(
        spacing(&parked).iter().all(|ms| *ms >= 750),
        "{:?}",
        spacing(&parked)
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn the_last_detach_parks() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let server = Server::start_with_park(
        fast_limits(),
        state.clone(),
        prompt_parks(60_000, 60_000, 60_000),
    );
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "exec cat"]}))
        .await;
    c.open(1, json!({"session": session.id})).await;
    c.bootstrap(1).await;
    c.send(FrameType::Input, 1, b"detached-line\n").await;
    c.output_until(1, b"detached-line").await;
    assert!(
        generations(&state, &session.id).is_empty(),
        "no park within the quiet time"
    );
    c.send(FrameType::Close, 1, &[]).await;
    loop {
        let (header, payload) = c.recv_on(1).await;
        if header.frame_type == FrameType::Closed {
            let closed: Closed = serde_json::from_slice(&payload).unwrap();
            assert_eq!(closed.reason, ClosedReason::Closed);
            break;
        }
        assert_eq!(header.frame_type, FrameType::Output);
    }
    wait_parked_text(&state, &session.id, "detached-line").await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_graceful_stop_parks_and_a_restart_restores() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let mut a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    let session = c
        .create(json!({
            "label": "work",
            "argv": ["/bin/sh", "-c", "printf '\\033]2;parked title\\007'; echo hello-park; exec cat"],
        }))
        .await;
    wait_text(&mut c, &session.id, "hello-park").await;
    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 30, "rows": 6}}),
    )
    .await;
    c.bootstrap(1).await;

    a.registry.stop().await;
    a.shutdown();
    assert_eq!(c.expect_closed(1).await, ClosedReason::Stopping);
    assert!(c.recv().await.is_none());
    let generation = generations(&state, &session.id)
        .pop()
        .expect("parked by the stop");
    assert_eq!(mode(&generation), 0o700);
    assert_eq!(std::fs::read_dir(&generation).unwrap().count(), 2);
    for file in ["session.json", "snapshot.ghostsnp"] {
        assert!(generation.join(file).is_file(), "{file}");
        assert_eq!(mode(&generation.join(file)), 0o600, "{file}");
    }
    assert_eq!(mode(&a.socket), 0o600);
    drop(c);
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    let page = c.list().await;
    assert_eq!(page.sessions.len(), 1);
    let restored = &page.sessions[0];
    assert_eq!(restored.id, session.id);
    assert_eq!(restored.status, Status::Restored);
    assert_eq!(restored.label, "work");
    assert_eq!(restored.title, "parked title");
    assert_eq!((restored.cols, restored.rows), (30, 6));
    assert_eq!(restored.attachments, []);
    assert!(restored.exit.is_none());

    let read = c.read(&session.id, 100).await;
    assert!(read.text.contains("hello-park"), "{:?}", read.text);
    assert_eq!(read.status, Status::Restored);
    assert!(read.cursor.is_none(), "no cursor from a park file");
    assert_eq!(
        c.err("send", json!({"session": session.id, "data": "aGk="}))
            .await,
        ErrorCode::NotRunning
    );
    assert_eq!(
        c.err(
            "resize",
            json!({"session": session.id, "cols": 1, "rows": 1})
        )
        .await,
        ErrorCode::NotRunning
    );
    assert_eq!(
        c.err("signal", json!({"session": session.id, "signal": "HUP"}))
            .await,
        ErrorCode::NotRunning
    );

    c.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 80, "rows": 24}}),
    )
    .await;
    let boot = c.bootstrap(1).await;
    assert_eq!(boot.attached.session.status, Status::Restored);
    assert!(boot.attached.snapshot_bytes.is_some());
    assert_eq!(
        (boot.attached.cols, boot.attached.rows),
        (30, 6),
        "the parked size"
    );
    assert!(boot.text().contains("hello-park"), "{:?}", boot.text());
    assert_eq!(boot.stream, []);
    c.send(FrameType::Close, 1, &[]).await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
    c.wait_attachments(&session.id, 0).await;

    c.ok("remove", json!({"session": session.id})).await;
    for _ in 0..1000 {
        if !sessions_dir(&state).join(&session.id).exists() {
            break;
        }
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
    assert!(!sessions_dir(&state).join(&session.id).exists());
    assert_eq!(
        c.err("inspect", json!({"session": session.id})).await,
        ErrorCode::NoSuchSession
    );
}

#[tokio::test]
async fn relabeling_a_restored_session_retries_a_failed_save_at_stop() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "echo saved; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "saved").await;
    a.registry.stop().await;
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    let shared = b.registry.get(&session.id).unwrap();
    let blocker = shared
        .lock()
        .unwrap()
        .parked()
        .unwrap()
        .snapshot_path
        .with_file_name(".session.json");
    std::fs::create_dir(&blocker).unwrap();
    c.ok("label", json!({"session": session.id, "label": "renamed"}))
        .await;
    b.registry.park(&shared).await;
    std::fs::remove_dir(&blocker).unwrap();
    b.registry.stop().await;
    drop(b);

    let d = start_with(fast_limits(), state);
    let mut c = client(&d).await;
    assert_eq!(c.inspect(&session.id).await.label, "renamed");
    assert_eq!(c.read(&session.id, 0).await.text, "saved\n");
}

#[tokio::test(flavor = "multi_thread")]
async fn keep_parks_at_exit_and_restores_as_exited() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    c.ok("subscribe", json!({})).await;
    let session = c
        .create(json!({
            "on_exit": "keep",
            "argv": ["/bin/sh", "-c",
                "printf '\\033]7501;state=working:app=cargo:id=build\\033\\\\'; printf '\\033]7501;state=error:id=last:app=cargo\\033\\\\'; echo done-keep; exit 3"],
        }))
        .await;
    let exited = c.wait_exit(&session.id).await;
    assert_eq!(exited.exit, Some(Exit::Code { code: 3 }));
    wait_parked_text(&state, &session.id, "done-keep").await;
    drop(c);
    a.registry.stop().await;
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    let loaded = c.inspect(&session.id).await;
    assert_eq!(loaded.status, Status::Exited);
    assert_eq!(loaded.exit, Some(Exit::Code { code: 3 }));
    assert_eq!(loaded.on_exit, OnExit::Keep);
    let records = loaded.program_status.unwrap();
    assert_eq!(
        records
            .iter()
            .map(|r| (r.id.as_str(), r.state))
            .collect::<Vec<_>>(),
        vec![("last", proto::ProgramState::Error)]
    );
    assert!(c.read(&session.id, 0).await.text.contains("done-keep"));
}

#[tokio::test(flavor = "multi_thread")]
async fn shutdown_saves_an_accepted_ack_and_rejects_late_metadata_edits() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let mut file = park_file(OTHER);
    let unseen = |id| StatusRecord {
        seen: Some(false),
        ..record(id, ProgramState::Done, None)
    };
    file.session.program_status = Some(vec![unseen("first"), unseen("second")]);
    let terminal = ghostty_vt::Terminal::new(20, 5).unwrap();
    let snapshot = ghostty_vt::snapshot::encode(&terminal).unwrap();
    server::park::write(&sessions_dir(&state), &file, 1, &snapshot).unwrap();

    let server = start_with(fast_limits(), state.clone());
    let mut c = client(&server).await;
    let session = server.registry.get(OTHER).unwrap();
    let lock = session.lock().unwrap().park_lock.clone();
    let held = lock.lock().await;
    let ack = json!({"session": OTHER, "record_ids": ["first"]});
    assert_eq!(
        c.ok("ack", ack.clone()).await,
        json!({"record_ids": ["first"]})
    );
    let accepted = c.inspect(OTHER).await;
    c.ok("subscribe", json!({})).await;

    tokio::join!(biased; server.registry.stop(), async {
        for (method, params) in [
            ("label", json!({"session": OTHER, "label": "late"})),
            ("ack", json!({"session": OTHER})),
            ("ack", ack),
        ] {
            let error = c.request(method, params).await.unwrap_err();
            assert_eq!(error.code, ErrorCode::Internal);
            assert_eq!(error.message, "server stopping");
        }
        assert_eq!(c.inspect(OTHER).await, accepted);
        assert!(c.events.is_empty());
        drop(held);
    });

    let restarted = start_with(fast_limits(), state);
    assert_eq!(client(&restarted).await.inspect(OTHER).await, accepted);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_stop_parks_an_exited_session_whose_final_park_is_waiting() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    c.ok("subscribe", json!({})).await;
    let session = c
        .create(json!({"on_exit": "keep", "argv": ["/bin/sh", "-c", "read go; echo held; exit 4"]}))
        .await;
    let park_lock = a
        .registry
        .get(&session.id)
        .unwrap()
        .lock()
        .unwrap()
        .park_lock
        .clone();
    let held = park_lock.lock().await;
    c.ok("send", json!({"session": session.id, "data": b64("go\n")}))
        .await;
    assert_eq!(
        c.wait_exit(&session.id).await.exit,
        Some(Exit::Code { code: 4 })
    );
    assert_eq!(generations(&state, &session.id), Vec::<PathBuf>::new());
    drop(c);
    let registry = a.registry.clone();
    let stop = tokio::spawn(async move { registry.stop().await });
    tokio::time::sleep(Duration::from_millis(50)).await;
    drop(held);
    stop.await.unwrap();
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    let loaded = c.inspect(&session.id).await;
    assert_eq!(
        (loaded.status, loaded.exit),
        (Status::Exited, Some(Exit::Code { code: 4 }))
    );
    assert!(c.read(&session.id, 0).await.text.contains("held"));
}

#[tokio::test(flavor = "multi_thread")]
async fn program_status_records_follow_the_protocol() {
    let server = start(Limits {
        records: 2,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    c.ok("subscribe", json!({})).await;
    let session = c.create(json!({})).await;
    let id = session.id.clone();
    let report = |body: &str| json!({"session": id, "data": b64(format!("printf '\\033]7501;{body}\\033\\\\'\n"))});

    c.ok("send", report("state=working:app=cargo:progress=40"))
        .await;
    let record = event_where(&mut c, |e| match e {
        Event::ProgramStatusChanged {
            id: sid, record, ..
        } if *sid == session.id => Some(record.clone()),
        _ => None,
    })
    .await;
    assert_eq!(
        (record.id.as_str(), record.state),
        ("", proto::ProgramState::Working)
    );
    assert_eq!(
        (record.app.as_deref(), record.progress),
        (Some("cargo"), Some(40))
    );
    assert!(record.title.is_none() && record.msg.is_none() && record.kind.is_none());

    c.ok(
        "send",
        report("state=blocked:kind=permission:id=deploy/us:msg=QXBwbHk/"),
    )
    .await;
    let record = event_where(&mut c, |e| match e {
        Event::ProgramStatusChanged { record, .. } if record.id == "deploy/us" => {
            Some(record.clone())
        }
        _ => None,
    })
    .await;
    assert_eq!(record.kind.as_deref(), Some("permission"));
    assert_eq!(record.msg.as_deref(), Some("Apply?"));
    assert!(record.app.is_none(), "stored as reported");
    let inspected = c.inspect(&session.id).await;
    let records = inspected.program_status.unwrap();
    assert_eq!(records.len(), 2);
    assert_eq!(
        records
            .iter()
            .find(|r| r.id == "deploy/us")
            .unwrap()
            .app
            .as_deref(),
        Some("cargo"),
        "app from the nearest ancestor"
    );

    c.ok("send", report("state=done:id=third")).await;
    let removed = event_where(&mut c, |e| match e {
        Event::ProgramStatusRemoved { record_ids, .. } => Some(record_ids.clone()),
        _ => None,
    })
    .await;
    assert_eq!(removed, vec![String::new()]);

    c.ok(
        "send",
        json!({"session": session.id, "data": b64("printf '\\033]133;A\\033\\\\'\n")}),
    )
    .await;
    let removed = event_where(&mut c, |e| match e {
        Event::ProgramStatusRemoved { record_ids, .. } => Some(record_ids.clone()),
        _ => None,
    })
    .await;
    assert_eq!(removed, vec!["deploy/us".to_string()]);

    c.ok("send", report("state=clear")).await;
    let removed = event_where(&mut c, |e| match e {
        Event::ProgramStatusRemoved { record_ids, .. } => Some(record_ids.clone()),
        _ => None,
    })
    .await;
    assert_eq!(removed, vec!["third".to_string()]);
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.program_status, Some(vec![]));
}

fn registry(dir: &Path) -> std::io::Result<std::sync::Arc<server::Registry>> {
    server::Registry::new(server::Config {
        limits: fast_limits(),
        log_dir: None,
        preserve_env: false,
        shell: vec!["/bin/sh".into()],
        home: dir.to_path_buf(),
        version: "test".into(),
        state_dir: dir.join("state"),
        socket: server::AbsolutePath::new(&dir.join("sock")).unwrap(),
        park: server::ParkTiming::default(),
    })
}

#[tokio::test]
async fn immediate_remove_on_a_plain_thread_leaves_a_busy_save_for_stop() {
    let dir = tempfile::tempdir().unwrap();
    let sessions = sessions_dir(&dir.path().join("state"));
    let terminal = ghostty_vt::Terminal::new(20, 5).unwrap();
    let snapshot = ghostty_vt::snapshot::encode(&terminal).unwrap();
    server::park::write(&sessions, &park_file(OTHER), 1, &snapshot).unwrap();

    let server = registry(dir.path()).unwrap();
    let session = server.get(OTHER).unwrap();
    let saving = session.lock().unwrap().park_lock.clone();
    let guard = saving.lock().await;
    let caller = server.clone();
    std::thread::spawn(move || caller.remove(OTHER))
        .join()
        .unwrap()
        .unwrap();
    assert!(server.get(OTHER).is_err());

    let mut stop = std::pin::pin!(server.stop());
    assert!(futures_util::poll!(&mut stop).is_pending());
    drop(guard);
    tokio::time::timeout(Duration::from_secs(5), stop)
        .await
        .unwrap();
    let next = registry(dir.path()).unwrap();
    assert!(next.get(OTHER).is_err());
    next.stop().await;
}

#[tokio::test(flavor = "multi_thread")]
async fn the_lock_refuses_a_second_server() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state);
    let second = || registry(dir.path());
    assert_eq!(
        second().err().map(|e| e.kind()),
        Some(std::io::ErrorKind::WouldBlock),
        "the first server holds the lock"
    );
    a.registry.stop().await;
    assert!(second().is_ok(), "a stopped server has released it");
}

#[tokio::test(flavor = "multi_thread")]
async fn loading_keeps_the_newest_complete_generation_only() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let id = "11111111-2222-3333-4444-555555555555";
    let session_dir = sessions_dir(&state).join(id);
    let mut file = park_file(id);
    file.session = Session {
        label: "old".into(),
        rows: 1,
        argv: vec!["/bin/sh".into()],
        pid: Some(1),
        title: "t".into(),
        pwd: "/tmp".into(),
        offset: 7,
        marker: 2,
        program_status: Some(vec![
            record("", proto::ProgramState::Working, None),
            record("k", proto::ProgramState::Done, Some("a")),
        ]),
        ..file.session
    };
    for generation in ["50", "100", "200", ".300"] {
        let dir = session_dir.join(generation);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("session.json"), serde_json::to_vec(&file).unwrap()).unwrap();
        if generation != "200" {
            let mut term = ghostty_vt::Terminal::new(20, 1).unwrap();
            term.vt_write(format!("line one\r\nline two {generation}").as_bytes());
            std::fs::write(
                dir.join("snapshot.ghostsnp"),
                ghostty_vt::snapshot::encode(&term).unwrap(),
            )
            .unwrap();
        }
    }
    std::fs::create_dir_all(sessions_dir(&state).join("empty").join("1")).unwrap();

    let server = start_with(fast_limits(), state.clone());
    let mut c = client(&server).await;
    let page = c.list().await;
    assert_eq!(page.sessions.len(), 1);
    let s = &page.sessions[0];
    assert_eq!(
        (s.status, s.pid, s.attachments.len(), s.offset, s.marker),
        (Status::Restored, None, 0, 7, 2)
    );
    let names: Vec<String> = std::fs::read_dir(&session_dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, vec!["100"]);
    assert!(!sessions_dir(&state).join("empty").exists());
    assert_eq!(c.read(id, 1).await.text, "line one\nline two 100\n");
    assert_eq!(c.read(id, 0).await.text, "line two 100\n");
    assert_eq!(c.read(id, 5).await.text, "line one\nline two 100\n");
    let inspected = c.inspect(id).await;
    assert_eq!(
        inspected
            .program_status
            .unwrap()
            .iter()
            .map(|r| r.id.clone())
            .collect::<Vec<_>>(),
        vec!["k".to_string()],
        "the working record is dropped on load"
    );

    c.open(
        1,
        json!({"session": id, "viewport": {"cols": 80, "rows": 24},
        "resume": {"incarnation": server.registry.incarnation, "offset": 7, "marker": 3}}),
    )
    .await;
    assert_eq!(c.expect_error(1).await, ErrorCode::InvalidRequest);
    std::fs::write(session_dir.join("100/snapshot.ghostsnp"), b"GHOSTSNP").unwrap();
    assert_eq!(
        c.err("read", json!({"session": id})).await,
        ErrorCode::Internal
    );
    c.open(
        1,
        json!({"session": id, "viewport": {"cols": 80, "rows": 24}}),
    )
    .await;
    assert_eq!(c.expect_error(1).await, ErrorCode::Internal);
    c.wait_attachments(id, 0).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn a_failed_snapshot_lookup_preserves_both_generations_until_restart() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let sessions = sessions_dir(&state);
    let mut term = ghostty_vt::Terminal::new(20, 5).unwrap();
    let snapshot = ghostty_vt::snapshot::encode(&term).unwrap();
    server::park::write(&sessions, &park_file(OTHER), 1, &snapshot).unwrap();
    let session = sessions.join(OTHER);
    let older = session.join("1");
    let newest = session.join("2");
    std::fs::create_dir(&newest).unwrap();
    std::fs::copy(older.join("session.json"), newest.join("session.json")).unwrap();
    let path = newest.join("snapshot.ghostsnp");
    std::os::unix::fs::symlink("snapshot.ghostsnp", &path).unwrap();

    let server = start_with(fast_limits(), state.clone());
    assert_eq!(client(&server).await.list().await.sessions, []);
    server.registry.stop().await;
    assert!(path.is_symlink());
    assert!(older.join("session.json").is_file());
    assert!(older.join("snapshot.ghostsnp").is_file());

    std::fs::remove_file(&path).unwrap();
    term.vt_write(b"newest");
    std::fs::write(&path, ghostty_vt::snapshot::encode(&term).unwrap()).unwrap();
    let restarted = start_with(fast_limits(), state);
    let mut c = client(&restarted).await;
    assert!(c.read(OTHER, 0).await.text.contains("newest"));
    assert!(!older.exists());
}

#[tokio::test(flavor = "multi_thread")]
async fn a_park_of_another_version_is_skipped_without_deleting_it() {
    let id = "11111111-2222-3333-4444-555555555555";
    let mut older = serde_json::to_value(park_file(id)).unwrap();
    older["version"] = (server::park::VERSION - 1).into();
    let mut unversioned = serde_json::to_value(park_file(id)).unwrap();
    unversioned.as_object_mut().unwrap().remove("version");
    unversioned["protocol"] = 1.into();
    for file in [older, unversioned] {
        let dir = tempfile::tempdir().unwrap();
        let state = dir.path().join("state");
        let sessions = sessions_dir(&state);
        server::park::write(&sessions, &park_file(id), 50, b"GHOSTSNP").unwrap();
        let session = sessions.join(id);
        let pending = session.join(".200");
        std::fs::create_dir(&pending).unwrap();
        std::fs::write(pending.join("session.json"), b"pending").unwrap();
        let generation = session.join("100");
        std::fs::create_dir_all(&generation).unwrap();
        std::fs::write(generation.join("session.json"), file.to_string()).unwrap();
        std::fs::write(generation.join("snapshot.ghostsnp"), b"GHOSTSNP").unwrap();

        let server = start_with(fast_limits(), state.clone());
        let mut c = client(&server).await;
        assert_eq!(c.list().await.sessions.len(), 0, "{file}");
        assert!(generation.join("session.json").is_file(), "{file}");
        assert!(session.join("50/snapshot.ghostsnp").is_file());
        assert!(pending.join("session.json").is_file());
    }
}

const OTHER: &str = "99999999-2222-3333-4444-555555555555";

fn park_file(id: &str) -> server::park::ParkFile {
    server::park::ParkFile {
        version: server::park::VERSION,
        engine: ghostty_vt::ENGINE.into(),
        parked_at: "2026-10-18T00:00:00Z".into(),
        session: Session {
            id: id.into(),
            label: String::new(),
            status: Status::Running,
            argv: vec!["cat".into()],
            cwd: "/".into(),
            pid: None,
            cols: 20,
            rows: 5,
            title: String::new(),
            pwd: String::new(),
            on_exit: OnExit::Keep,
            created_at: "2026-10-18T00:00:00Z".into(),
            exited_at: None,
            exit: None,
            offset: 0,
            marker: 0,
            attachments: Vec::new(),
            command: None,
            program_status: None,
            attention: None,
            size: SizeInfo::default(),
        },
        commands: Vec::new(),
    }
}

fn record(id: &str, state: proto::ProgramState, app: Option<&str>) -> StatusRecord {
    StatusRecord {
        id: id.into(),
        state,
        kind: None,
        app: app.map(Into::into),
        title: None,
        msg: None,
        progress: None,
        updated_at: "x".into(),
        seen: None,
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_session_parked_by_another_engine_is_skipped_without_deleting_it() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let other_dir = sessions_dir(&state).join(OTHER).join("100");
    std::fs::create_dir_all(&other_dir).unwrap();
    let mut other = park_file(OTHER);
    other.engine = "ghostty-vt@0.0.0+none".into();
    std::fs::write(
        other_dir.join("session.json"),
        serde_json::to_vec(&other).unwrap(),
    )
    .unwrap();
    std::fs::write(other_dir.join("snapshot.ghostsnp"), b"GHOSTSNP").unwrap();
    let server = start_with(fast_limits(), state);
    let mut c = client(&server).await;
    assert_eq!(c.list().await.sessions, []);
    assert_eq!(
        c.err("read", json!({"session": OTHER})).await,
        ErrorCode::NoSuchSession
    );
    assert!(other_dir.join("session.json").is_file());
    assert!(other_dir.join("snapshot.ghostsnp").is_file());
}

#[tokio::test(flavor = "multi_thread")]
async fn a_park_naming_another_session_is_skipped() {
    let tmp = tempfile::tempdir().unwrap();
    let state = tmp.path().to_path_buf();
    let dir = sessions_dir(&state).join("mislabeled").join("1");
    std::fs::create_dir_all(&dir).unwrap();
    let file = park_file(OTHER);
    std::fs::write(dir.join("session.json"), serde_json::to_vec(&file).unwrap()).unwrap();
    std::fs::write(dir.join("snapshot.ghostsnp"), b"GHOSTSNP").unwrap();

    let server = start_with(fast_limits(), state.clone());
    let mut c = client(&server).await;
    let page = c.list().await;
    assert_eq!(page.sessions, []);
    assert!(dir.join("session.json").is_file(), "the directory is kept");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_stopped_server_leaves_the_directory_to_its_successor() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c", "echo left-behind; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "left-behind").await;
    a.registry.stop().await;
    assert!(c.recv().await.is_none(), "closed by the stop");
    assert_eq!(
        a.registry
            .create(CreateParams::default())
            .map(|s| s.id)
            .err(),
        Some((ErrorCode::Internal, "server stopping".into()))
    );

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    tokio::time::sleep(Duration::from_millis(600)).await;
    let page = c.list().await;
    assert_eq!(page.sessions.len(), 1);
    assert!(c.read(&session.id, 0).await.text.contains("left-behind"));
    assert_eq!(generations(&state, &session.id).len(), 1);
    drop(a);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_prompt_start_in_the_same_read_still_drops_the_working_record() {
    let server = start(fast_limits());
    let mut c = client(&server).await;
    let session = c
        .create(json!({"argv": ["/bin/sh", "-c",
            "printf '\\033]7501;state=working:id=w\\033\\\\\\033]133;A\\033\\\\'; echo same-chunk; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "same-chunk").await;
    let inspected = c.inspect(&session.id).await;
    assert_eq!(inspected.program_status, Some(vec![]));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_parked_read_takes_scrollback_from_the_history_only() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let a = start_with(fast_limits(), state.clone());
    let mut c = client(&a).await;
    let session = c
        .create(json!({"rows": 10, "argv": ["/bin/sh", "-c",
            "seq 1 40; printf '\\033[H\\033[2J'; echo TOP; exec cat"]}))
        .await;
    wait_text(&mut c, &session.id, "TOP").await;
    let live_screen = c.read(&session.id, 0).await.text;
    let live_two = c.read(&session.id, 2).await.text;
    assert_eq!(live_screen, "TOP\n");
    assert_eq!(live_two, "30\n31\nTOP\n");
    a.registry.stop().await;
    drop(c);
    drop(a);

    let b = start_with(fast_limits(), state.clone());
    let mut c = client(&b).await;
    assert_eq!(c.read(&session.id, 0).await.text, live_screen);
    assert_eq!(c.read(&session.id, 2).await.text, live_two);
    let generation = generations(&state, &session.id).pop().unwrap();
    std::fs::write(generation.join("snapshot.ghostsnp"), b"broken").unwrap();
    assert_eq!(
        c.err("read", json!({"session": session.id, "scrollback": 2}))
            .await,
        ErrorCode::Internal
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_deferred_remove_keeps_a_parked_session_until_the_grace() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let limits = Limits {
        remove_grace: 60_000,
        ..fast_limits()
    };
    let a = start_with(limits, state.clone());
    let mut c = client(&a).await;
    let session = c
        .create(json!({
            "on_exit": "keep",
            "argv": ["/bin/sh", "-c",
                "awk 'BEGIN { s = sprintf(\"%1000s\", \"\"); gsub(/ /, \"a\", s); for (i = 0; i < 3000; i++) print s; print \"filled\" }'; exec cat"],
            "cols": 200, "rows": 5,
        }))
        .await;
    wait_text(&mut c, &session.id, "filled").await;
    drop(c);
    a.registry.stop().await;
    drop(a);
    assert!(
        !generations(&state, &session.id).is_empty(),
        "parked by the stop"
    );

    let b = start_with(limits, state.clone());
    let mut c = client(&b).await;
    let mut idle = client(&b).await;
    idle.open(1, json!({"session": session.id})).await;
    idle.attached(1).await;
    c.wait_attachments(&session.id, 1).await;
    c.ok("remove", json!({"session": session.id})).await;
    c.open(2, json!({"session": session.id})).await;
    assert!(c.bootstrap(2).await.text().contains("filled"));
    b.registry.stop().await;
    drop(b);
    let d = start_with(limits, state);
    let mut c = client(&d).await;
    assert_eq!(
        c.err("inspect", json!({"session": session.id})).await,
        ErrorCode::NoSuchSession
    );
}

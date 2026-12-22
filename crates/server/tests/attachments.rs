use std::time::Duration;

use proto::*;
use serde_json::{Value, json};
use testkit::*;

async fn client_named(server: &Server, name: &str, version: &str) -> Client {
    let mut c = Client::connect(server).await;
    c.hello_as(name, version, Some(ghostty_vt::ENGINE)).await;
    c
}

async fn changed_until(c: &mut Client, id: &str, pick: impl Fn(&Session) -> bool) -> Session {
    event_where(c, |event| match event {
        Event::SessionChanged { session } if session.id == id && pick(session) => {
            Some(session.clone())
        }
        _ => None,
    })
    .await
}

async fn closed_on(c: &mut Client, channel: u32) -> Closed {
    loop {
        let (header, payload) = c.recv_on(channel).await;
        if header.frame_type == FrameType::Closed {
            return serde_json::from_slice(&payload).unwrap();
        }
    }
}

fn size_of(s: &Session) -> (u16, u16) {
    (s.cols, s.rows)
}

fn viewport(cols: u16, rows: u16) -> Cells {
    Cells { cols, rows }
}

#[tokio::test(flavor = "multi_thread")]
async fn the_list_follows_open_input_viewport_and_close() {
    let server = start(fast_limits());
    let mut ctl = client(&server).await;
    ctl.ok("subscribe", json!({})).await;
    let session = ctl
        .create(json!({"argv": ["/bin/cat"], "cols": 20, "rows": 5}))
        .await;
    assert_eq!(session.attachments, []);
    assert_eq!(session.size, SizeInfo::default());

    let mut one = client_named(&server, "one\u{1}", &"9".repeat(40)).await;
    one.open(
        1,
        json!({"session": session.id, "viewport": {"cols": 30, "rows": 8}}),
    )
    .await;
    let boot = one.bootstrap(1).await;
    let opened = changed_until(&mut ctl, &session.id, |s| s.attachments.len() == 1).await;
    let first = &opened.attachments[0];
    assert_eq!(
        (&first.client.name, first.client.version.len()),
        (&"one?".to_string(), 32),
        "the HELLO client, cut to 32 bytes, control characters replaced"
    );
    assert!(!first.read_only);
    assert_eq!(first.viewport, Some(viewport(30, 8)));
    assert!(first.last_input.is_none());
    first.since.parse::<jiff::Timestamp>().unwrap();
    assert_eq!(
        opened.size.owner,
        Some(first.channel),
        "the latest report is the opener's"
    );
    assert_eq!(
        boot.attached.session.attachments, opened.attachments,
        "ATTACHED carries the list with the new attachment"
    );

    let mut two = client_named(&server, "two", "2").await;
    two.open(1, json!({"session": session.id, "read_only": true}))
        .await;
    two.bootstrap(1).await;
    let both = changed_until(&mut ctl, &session.id, |s| s.attachments.len() == 2).await;
    let second = &both.attachments[1];
    assert_eq!(both.attachments[0].channel, first.channel, "in open order");
    assert_ne!(
        second.channel, first.channel,
        "unique on the server, though both use channel 1"
    );
    assert_eq!(
        (
            second.client.name.as_str(),
            second.read_only,
            second.viewport
        ),
        ("two", true, None)
    );

    one.send(FrameType::Input, 1, b"x").await;
    inspect_until(&mut ctl, &session.id, |s| {
        s.attachments[0].last_input.is_some()
    })
    .await;
    ctl.ok("label", json!({"session": session.id, "label": "after"}))
        .await;
    loop {
        match ctl.event().await {
            Event::SessionChanged { session: s } if s.id == session.id => {
                assert_eq!(s.label, "after", "input sent no session_changed");
                break;
            }
            _ => {}
        }
    }

    one.send_json(FrameType::Viewport, 1, &json!({"cols": 40, "rows": 10}))
        .await;
    let reported = changed_until(&mut ctl, &session.id, |s| {
        s.attachments[0].viewport == Some(viewport(40, 10))
    })
    .await;
    assert_eq!(size_of(&reported), (40, 10));

    one.send(FrameType::Close, 1, b"").await;
    assert_eq!(closed_on(&mut one, 1).await.reason, ClosedReason::Closed);
    let closed = changed_until(&mut ctl, &session.id, |s| s.attachments.len() == 1).await;
    assert_eq!(closed.attachments[0].channel, second.channel);
    assert_eq!(closed.size.owner, None, "the owner went with it");
}

#[tokio::test(flavor = "multi_thread")]
async fn detach_closes_another_connections_attachment() {
    let server = start(fast_limits());
    let mut viewer = client(&server).await;
    let session = viewer.create(json!({"argv": ["/bin/cat"]})).await;
    viewer.open(3, json!({"session": session.id})).await;
    viewer.bootstrap(3).await;

    let mut ctl = Client::connect(&server).await;
    ctl.hello_with(None).await;
    let channel = ctl.inspect(&session.id).await.attachments[0].channel;
    ctl.ok(
        "detach",
        json!({"session": session.id, "channel": channel, "reason": "taken over"}),
    )
    .await;
    assert_eq!(
        closed_on(&mut viewer, 3).await,
        Closed {
            reason: ClosedReason::Detached,
            message: Some("taken over".into()),
        }
    );
    ctl.wait_attachments(&session.id, 0).await;
    viewer.open(3, json!({"session": session.id})).await;
    viewer.bootstrap(3).await;

    let detach = |channel: Value| json!({"session": session.id, "channel": channel});
    assert_eq!(
        ctl.err("detach", detach(json!(channel))).await,
        ErrorCode::NoSuchAttachment,
        "a channel is never reused"
    );
    assert_eq!(
        ctl.err("detach", json!({"session": "nope", "channel": channel}))
            .await,
        ErrorCode::NoSuchSession
    );
    let reopened = ctl.inspect(&session.id).await.attachments[0].channel;
    assert_eq!(
        ctl.err(
            "detach",
            json!({"session": session.id, "channel": reopened,
                   "reason": "x".repeat(proto::cap(fast_limits().text) + 1)})
        )
        .await,
        ErrorCode::LimitExceeded
    );
    ctl.ok("end", json!({"session": session.id})).await;
    inspect_until(&mut ctl, &session.id, |s| s.status == Status::Exited).await;
    ctl.ok("detach", detach(json!(reopened))).await;
    assert_eq!(
        closed_on(&mut viewer, 3).await,
        Closed {
            reason: ClosedReason::Detached,
            message: None
        }
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn each_policy_with_two_attachments() {
    let server = start(fast_limits());
    let mut a = client(&server).await;
    let mut b = client(&server).await;
    let mut ctl = client(&server).await;
    let session = ctl
        .create(json!({"argv": ["/bin/cat"], "cols": 20, "rows": 5}))
        .await;
    let id = session.id.as_str();
    a.open(
        1,
        json!({"session": id, "viewport": {"cols": 100, "rows": 30}}),
    )
    .await;
    a.bootstrap(1).await;
    b.open(
        1,
        json!({"session": id, "viewport": {"cols": 80, "rows": 40}}),
    )
    .await;
    b.bootstrap(1).await;
    let s = ctl.inspect(id).await;
    let (ca, cb) = (s.attachments[0].channel, s.attachments[1].channel);

    assert_eq!((size_of(&s), s.size.owner), ((80, 40), Some(cb)));
    a.send_json(FrameType::Viewport, 1, &json!({"cols": 100, "rows": 30}))
        .await;
    let s = inspect_until(&mut ctl, id, |s| size_of(s) == (100, 30)).await;
    assert_eq!(
        s.size,
        SizeInfo {
            policy: SizePolicy::Latest,
            owner: Some(ca)
        }
    );

    ctl.ok("resize", json!({"session": id, "policy": "smallest"}))
        .await;
    let s = ctl.inspect(id).await;
    assert_eq!(
        (size_of(&s), s.size.policy, s.size.owner),
        ((80, 30), SizePolicy::Smallest, None)
    );
    a.send_json(FrameType::Viewport, 1, &json!({"cols": 120, "rows": 50}))
        .await;
    inspect_until(&mut ctl, id, |s| size_of(s) == (80, 40)).await;
    b.send_json(FrameType::Viewport, 1, &json!({"cols": 60, "rows": 20}))
        .await;
    inspect_until(&mut ctl, id, |s| size_of(s) == (60, 20)).await;
    ctl.ok("resize", json!({"session": id, "cols": 200, "rows": 60}))
        .await;
    assert_eq!(size_of(&ctl.inspect(id).await), (200, 60));
    a.send_json(FrameType::Viewport, 1, &json!({"cols": 120, "rows": 50}))
        .await;
    inspect_until(&mut ctl, id, |s| size_of(s) == (60, 20)).await;

    ctl.ok("resize", json!({"session": id, "policy": "fixed"}))
        .await;
    ctl.ok("subscribe", json!({})).await;
    a.send_json(FrameType::Viewport, 1, &json!({"cols": 70, "rows": 25}))
        .await;
    let s = changed_until(&mut ctl, id, |s| {
        s.attachments[0].viewport == Some(viewport(70, 25))
    })
    .await;
    tokio::time::sleep(Duration::from_millis(80)).await;
    let s2 = ctl.inspect(id).await;
    assert_eq!(
        (size_of(&s), size_of(&s2), s2.size.owner),
        ((60, 20), (60, 20), None)
    );
    ctl.ok("resize", json!({"session": id, "cols": 90, "rows": 25}))
        .await;
    assert_eq!(size_of(&ctl.inspect(id).await), (90, 25));

    ctl.ok("resize", json!({"session": id, "policy": "smallest"}))
        .await;
    assert_eq!(size_of(&ctl.inspect(id).await), (60, 20));
    b.send(FrameType::Close, 1, b"").await;
    assert_eq!(closed_on(&mut b, 1).await.reason, ClosedReason::Closed);
    inspect_until(&mut ctl, id, |s| size_of(s) == (70, 25)).await;

    ctl.ok(
        "resize",
        json!({"session": id, "policy": "fixed", "cols": 33}),
    )
    .await;
    let s = ctl.inspect(id).await;
    assert_eq!((size_of(&s), s.size.policy), ((33, 25), SizePolicy::Fixed));

    assert_eq!(
        ctl.err("resize", json!({"session": id})).await,
        ErrorCode::InvalidRequest
    );
    assert_eq!(
        ctl.err("resize", json!({"session": id, "policy": "largest"}))
            .await,
        ErrorCode::InvalidRequest
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn the_policy_is_parked_and_restored() {
    let dir = tempfile::tempdir().unwrap();
    let state = dir.path().join("state");
    let mut a = Server::start_with_park(fast_limits(), state.clone(), prompt_parks(50, 50, 200));
    let mut c = client(&a).await;
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;
    let parked = |policy: &'static str| {
        move |json: &str| {
            serde_json::from_str::<Value>(json)
                .is_ok_and(|file| file["session"]["size"]["policy"] == policy)
        }
    };
    wait_parked(&state, &session.id, parked("latest")).await;
    c.ok("resize", json!({"session": session.id, "policy": "fixed"}))
        .await;
    wait_parked(&state, &session.id, parked("fixed")).await;
    a.shutdown();
    drop(c);
    drop(a);

    let b = start_with(fast_limits(), state);
    let mut c = client(&b).await;
    let restored = c.inspect(&session.id).await;
    assert_eq!(restored.status, Status::Restored);
    assert_eq!(
        restored.size,
        SizeInfo {
            policy: SizePolicy::Fixed,
            owner: None
        }
    );
    assert_eq!(restored.attachments, []);
    assert_eq!(
        c.err("resize", json!({"session": session.id, "policy": "latest"}))
            .await,
        ErrorCode::NotRunning
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn opens_beyond_the_limit_are_refused() {
    let server = start(Limits {
        attachments: 2,
        ..fast_limits()
    });
    let mut c = client(&server).await;
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;
    for channel in 1..=2 {
        c.open(channel, json!({"session": session.id})).await;
        c.bootstrap(channel).await;
    }
    c.open(3, json!({"session": session.id})).await;
    assert_eq!(c.expect_error(3).await, ErrorCode::LimitExceeded);
    c.send(FrameType::Close, 1, b"").await;
    assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
    c.wait_attachments(&session.id, 1).await;
    c.open(3, json!({"session": session.id})).await;
    c.bootstrap(3).await;
}

#[tokio::test(flavor = "multi_thread")]
async fn create_sets_the_initial_size_policy() {
    let server = start(fast_limits());
    let mut ctl = client(&server).await;
    let mut events = client(&server).await;
    let mut a = client(&server).await;
    let mut b = client(&server).await;
    events.ok("subscribe", json!({})).await;

    let fixed = ctl
        .create(json!({
            "argv": ["/bin/cat"],
            "cols": 120,
            "rows": 40,
            "size_policy": "fixed",
        }))
        .await;
    assert_eq!(
        fixed.size,
        SizeInfo {
            policy: SizePolicy::Fixed,
            owner: None,
        }
    );
    assert!(matches!(
        events.event().await,
        Event::SessionCreated { session }
            if session.id == fixed.id
                && session.size == SizeInfo { policy: SizePolicy::Fixed, owner: None }
    ));

    a.open(
        1,
        json!({"session": fixed.id, "viewport": {"cols": 80, "rows": 24}}),
    )
    .await;
    let boot = a.bootstrap(1).await;
    assert_eq!((boot.attached.cols, boot.attached.rows), (120, 40));
    assert_eq!(boot.attached.session.size.policy, SizePolicy::Fixed);
    assert_eq!(boot.attached.session.size.owner, None);
    let inspected = ctl.inspect(&fixed.id).await;
    assert_eq!(size_of(&inspected), (120, 40));
    assert_eq!(inspected.attachments[0].viewport, Some(viewport(80, 24)));

    let smallest = ctl
        .create(json!({
            "argv": ["/bin/cat"],
            "cols": 120,
            "rows": 40,
            "size_policy": "smallest",
        }))
        .await;
    assert_eq!(
        smallest.size,
        SizeInfo {
            policy: SizePolicy::Smallest,
            owner: None,
        }
    );
    a.open(
        2,
        json!({"session": smallest.id, "viewport": {"cols": 100, "rows": 30}}),
    )
    .await;
    let boot = a.bootstrap(2).await;
    assert_eq!((boot.attached.cols, boot.attached.rows), (100, 30));
    b.open(
        1,
        json!({"session": smallest.id, "viewport": {"cols": 80, "rows": 40}}),
    )
    .await;
    let boot = b.bootstrap(1).await;
    assert_eq!((boot.attached.cols, boot.attached.rows), (80, 30));
    let inspected = ctl.inspect(&smallest.id).await;
    assert_eq!(
        (
            size_of(&inspected),
            inspected.size.policy,
            inspected.size.owner
        ),
        ((80, 30), SizePolicy::Smallest, None)
    );
}

async fn two_equal_writers(server: &Server) -> (Client, Client, Session) {
    let mut ctl = client(server).await;
    let mut viewers = client(server).await;
    let id = ctl.create(json!({"argv":["/bin/cat"]})).await.id;
    for channel in [7, 8] {
        viewers
            .open(
                channel,
                json!({"session":id,"viewport":{"cols":80,"rows":24}}),
            )
            .await;
        viewers.bootstrap(channel).await;
    }
    let before = ctl.inspect(&id).await;
    (ctl, viewers, before)
}

#[tokio::test(flavor = "multi_thread")]
async fn a_claim_transfers_equal_size_and_blocks_a_late_follow() {
    let server = start(fast_limits());
    let (mut ctl, mut viewers, before) = two_equal_writers(&server).await;
    let id = before.id;
    let owner = before.attachments[0].channel;
    viewers
        .send_json(
            FrameType::Viewport,
            8,
            &json!({"cols":99,"rows":30,"intent":"follow"}),
        )
        .await;
    viewers
        .send_json(
            FrameType::Viewport,
            7,
            &json!({"cols":80,"rows":24,"intent":"claim"}),
        )
        .await;
    viewers
        .send_json(
            FrameType::Viewport,
            8,
            &json!({"cols":70,"rows":20,"intent":"follow"}),
        )
        .await;
    let s = viewers.inspect(&id).await;
    assert_eq!((s.size.owner, s.marker), (Some(owner), before.marker));
    assert_eq!(s.attachments[1].viewport, Some(viewport(99, 30)));
    tokio::time::sleep(Duration::from_millis(80)).await;
    assert_eq!(ctl.inspect(&id).await, s);
    ctl.ok("resize", json!({"session":id,"policy":"smallest"}))
        .await;
    assert_eq!(size_of(&ctl.inspect(&id).await), (80, 24));
    viewers
        .send_json(
            FrameType::Viewport,
            8,
            &json!({"cols":70,"rows":20,"intent":"claim"}),
        )
        .await;
    inspect_until(&mut ctl, &id, |s| size_of(s) == (70, 20)).await;
    ctl.ok("resize", json!({"session":id,"policy":"fixed"}))
        .await;
    viewers
        .send_json(
            FrameType::Viewport,
            7,
            &json!({"cols":60,"rows":16,"intent":"claim"}),
        )
        .await;
    let s = inspect_until(&mut ctl, &id, |s| {
        s.attachments[0].viewport == Some(viewport(60, 16))
    })
    .await;
    assert_eq!(size_of(&s), (70, 20));
}

#[tokio::test]
async fn the_owner_cannot_follow_over_another_writers_pending_report() {
    let server = start(fast_limits());
    let (mut ctl, _viewers, before) = two_equal_writers(&server).await;
    let id = before.id;
    let other = &before.attachments[0];
    let owner = &before.attachments[1];
    assert_eq!(before.size.owner, Some(owner.channel));
    let start = ctl.ok("subscribe", json!({})).await["latest"]
        .as_u64()
        .unwrap();
    let shared = server.registry.get(&id).unwrap();
    for (from, report) in [
        (other.channel, json!({"cols":110,"rows":32})),
        (
            owner.channel,
            json!({"cols":70,"rows":20,"intent":"follow","cell_width":9,"profile":{"scheme":"dark"}}),
        ),
    ] {
        server::session::report_viewport(
            &server.registry,
            &shared,
            from,
            serde_json::from_value(report).unwrap(),
        );
    }
    let s = changed_until(&mut ctl, &id, |_| true).await;
    assert_eq!(s.size.owner, Some(other.channel));
    assert_eq!(size_of(&s), (110, 32));
    assert_eq!(s.attachments[1].viewport, owner.viewport);
    assert_eq!(ctl.ok("subscribe", json!({})).await["latest"], start + 1);
    let s = shared.lock().unwrap();
    let effects = s.live().unwrap().term.handler();
    assert_eq!(effects.size.cell_width, None);
    assert_eq!(effects.scheme, None);
}

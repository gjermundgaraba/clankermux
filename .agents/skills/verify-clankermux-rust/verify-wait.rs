use proto::{OutputMatch, ProgramState, StatusMatch};

fn session(now: Instant, state: u8) -> Session {
    let mut stream = Stream::new(64, 8);
    stream.append(b"a\x1b[31mb\xff");
    stream.add_marker(crate::stream::MarkerKind::Resized { cols: 80, rows: 25 });
    let body = if state >= 2 {
        Body::Parked(Parked {
            offset: 23,
            marker: 1,
        })
    } else {
        Body::Live(Box::new(Live {
            stream,
            prompts: [1, 8].into(),
            last_output: now,
        }))
    };
    let mut records = Records {
        by_id: BTreeMap::new(),
        tick: 3,
    };
    for (tick, id) in [(1, ""), (2, "z"), (3, "a")] {
        let record = StatusRecord {
            id: id.into(),
            kind: None,
            title: None,
            msg: None,
            progress: Some(100),
            updated_at: "2026-12-01T12:00:00Z".into(),
            seen: Some(false),
            app: id.is_empty().then(|| "parent".into()),
            state: ProgramState::Done,
        };
        records.by_id.insert(id.into(), (record, tick));
    }
    Session {
        id: "wait".into(),
        exited_at: matches!(state, 1 | 2).then(String::new),
        exit: (state == 1).then_some(Exit::Code { code: 7 }),
        wake: Arc::new(Notify::new()),
        records,
        removed: false,
        body,
    }
}

fn compare(s: Session, until: Until, started: Instant, deadline: Option<Instant>, tick: u64) {
    let mut actual = Facts::new(until.clone(), Regex::new).map(|f| {
        Waiter::new(
            f,
            StreamCursor {
                offset: 1,
                marker: 0,
            },
        )
    });
    let original = crate::original::check(&s, until, started, deadline, tick);
    let observed = actual.as_mut().map_err(|e| e.clone()).and_then(|w| {
        w.started = started;
        w.status_since = tick;
        let regex = match &w.facts.output {
            Some(Needle::Regex(re)) => Some(re.as_str().to_owned()),
            _ => None,
        };
        let decision = match w.fallback(&s, deadline) {
            Ok(Check::Fired(result)) => Ok(Ok(result)),
            Ok(Check::Pending {
                notified,
                recheck_at,
            }) => {
                crate::notify(&s, notified);
                Ok(Err(recheck_at))
            }
            Err(e) => Err(e),
        };
        Ok((regex, decision))
    });
    assert_eq!(original, observed);
}

pub(crate) fn verify() {
    let now = Instant::now();
    send_status(now);
    let future = now + Duration::from_secs(86400);
    let mut count = 0;
    for pattern in [None, Some(""), Some("é."), Some("(")] {
        for bits in 0..16 {
            for state in 0..4 {
                for ms in [None, Some(0), Some(3600000)] {
                    for deadline in [None, Some(now), Some(future)] {
                        let until = Until {
                            exited: (bits & 1 != 0).then_some(true),
                            output: pattern.map(|re| OutputMatch {
                                text: None,
                                regex: Some(re.into()),
                            }),
                            status: (bits & 2 != 0).then(|| StatusMatch {
                                states: vec![ProgramState::Done],
                                record: None,
                            }),
                            prompt: (bits & 4 != 0).then_some(true),
                            quiet_ms: ms,
                        };
                        compare(
                            session(now, state),
                            until,
                            now,
                            deadline,
                            if bits & 8 != 0 { 3 } else { 1 },
                        );
                        count += 1;
                    }
                }
            }
        }
    }
    println!("Wait extraction: {count} paired decisions");
}

fn send_status(now: Instant) {
    let mut s = session(now, 0);
    let facts = Facts::new(
        Until {
            output: None,
            exited: None,
            status: Some(StatusMatch {
                states: vec![ProgramState::Done],
                record: None,
            }),
            prompt: None,
            quiet_ms: None,
        },
        Regex::new,
    )
    .unwrap();
    let waiter = Waiter::for_send(facts, &s);
    assert_eq!(waiter.status_since, 3);
    assert_eq!(waiter.after, s.cursor());
    assert!(matches!(
        waiter.fallback(&s, None),
        Ok(Check::Pending {
            recheck_at: None,
            ..
        })
    ));
    s.records.tick = 4;
    s.records.by_id.get_mut("z").unwrap().1 = 4;
    let Ok(Check::Fired(result)) = waiter.fallback(&s, None) else {
        panic!("missed status after send");
    };
    assert_eq!(result.record.unwrap().id, "z");
}

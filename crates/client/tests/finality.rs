use std::collections::HashMap;

use client::{Action, Attachment, Error, Frame};
use ghostty_vt::formatter;
use proto::*;
use serde::Deserialize;
use serde_json::{Value, json};
use testkit::*;

#[derive(Deserialize)]
struct Rule {
    initial: String,
    transitions: Vec<Value>,
    examples: Vec<Example>,
    projection: Vec<Example>,
    reconnect: Vec<Example>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Example {
    name: String,
    batches: Vec<Vec<Step>>,
    first_bad: Option<usize>,
}

#[derive(Debug, Deserialize, PartialEq)]
struct Step {
    connection: u32,
    channel: u32,
    #[serde(flatten)]
    event: Value,
}

fn rule() -> Rule {
    serde_json::from_str(include_str!("../../../spec/V2/finality.json")).unwrap()
}

fn first_bad(rule: &Rule, batches: &[Vec<Step>]) -> Option<usize> {
    let mut phases = HashMap::new();
    batches.iter().flatten().position(|step| {
        let key = (step.connection, step.channel);
        let kind = step.event["kind"].as_str().unwrap();
        match kind {
            "open" => {
                phases.insert(key, rule.initial.as_str());
            }
            "output" | "resized" | "exited" => {
                let phase = phases.entry(key).or_insert(rule.initial.as_str());
                let row = rule
                    .transitions
                    .iter()
                    .find(|row| row["phase"] == *phase && row["frame"] == kind)
                    .expect("a transition");
                let Some(next) = row["next"].as_str() else {
                    return true;
                };
                *phase = next;
            }
            "closed" | "snapshot" | "snapshot_end" | "disconnect" | "gap" | "not_running"
            | "rejected" => {}
            other => panic!("unknown observation {other}"),
        }
        false
    })
}

#[test]
fn projection_tracks_instances_across_batches() {
    let rule = rule();
    for case in rule
        .examples
        .iter()
        .chain(&rule.projection)
        .chain(&rule.reconnect)
    {
        assert_eq!(
            first_bad(&rule, &case.batches),
            case.first_bad,
            "{}",
            case.name
        );
    }
}

fn open(welcome: &Welcome, boot: &Bootstrap, channel: u32, bootstrap: bool) -> Attachment {
    assert_eq!(boot.stream, []);
    let mut a = Attachment::new();
    a.open(welcome);
    let mut send = |kind, payload| {
        a.handle(Frame::new(kind, channel, payload), &mut |_, _, _| {})
            .unwrap();
    };
    send(
        FrameType::Attached,
        serde_json::to_vec(&boot.attached).unwrap(),
    );
    send(FrameType::Snapshot, boot.ready.clone());
    send(FrameType::SnapshotReady, vec![]);
    if !bootstrap {
        send(FrameType::Snapshot, boot.rest.clone());
        send(FrameType::SnapshotEnd, vec![]);
    }
    a
}

struct Viewer {
    a: Attachment,
    text: String,
    size: (u16, u16),
    marker: u64,
    bootstrap: bool,
    held: Option<Action>,
}

impl Viewer {
    fn receive(&mut self, step: &Step, tail: &[u8], invalid: bool) {
        let event = &step.event;
        let offset = self.text.len() as u64;
        let seq = self.marker + 1;
        let mut expected = None;
        let (kind, payload) = match event["kind"].as_str().unwrap() {
            "output" => {
                let text = event["text"].as_str().unwrap();
                if !invalid {
                    self.text.push_str(text);
                    expected = Some(Action::Output(text.as_bytes().to_vec()));
                }
                (FrameType::Output, encode_output(offset, text.as_bytes()))
            }
            "resized" => {
                let cols = serde_json::from_value(event["cols"].clone()).unwrap();
                let rows = serde_json::from_value(event["rows"].clone()).unwrap();
                self.marker = seq;
                if !invalid {
                    self.size = (cols, rows);
                    expected = Some(Action::Resized { cols, rows });
                }
                let resize = Resized {
                    seq,
                    offset,
                    cols,
                    rows,
                };
                (FrameType::Resized, serde_json::to_vec(&resize).unwrap())
            }
            "exited" => {
                let code = serde_json::from_value(event["code"].clone()).unwrap();
                self.marker = seq;
                if !invalid {
                    expected = Some(Action::Exited(Exit::Code { code }));
                    if self.bootstrap {
                        self.held = expected.take();
                    }
                }
                let marker = Exited {
                    seq,
                    offset,
                    exit: Exit::Code { code },
                };
                (FrameType::Exited, serde_json::to_vec(&marker).unwrap())
            }
            "snapshot" => (FrameType::Snapshot, tail.to_vec()),
            "snapshot_end" => {
                self.bootstrap = false;
                expected = self.held.take();
                (FrameType::SnapshotEnd, vec![])
            }
            "closed" => {
                expected = Some(Action::Closed(Closed {
                    reason: ClosedReason::Closed,
                    message: None,
                }));
                (FrameType::Closed, br#"{"reason":"closed"}"#.to_vec())
            }
            other => panic!("unknown client event {other}"),
        };

        let mut actions = Vec::new();
        let frame = Frame::new(kind, step.channel, payload);
        if let Err(error) = self
            .a
            .handle(frame, &mut |action, _, _| actions.push(action))
        {
            assert!(invalid && matches!(error, Error::Protocol(_)), "{error}");
        }
        assert_eq!(actions, expected.as_slice(), "{step:?}");
        let ended = matches!(expected, Some(Action::Exited(_) | Action::Closed(_)));
        assert_eq!(
            self.a.ended(),
            !self.bootstrap && (invalid || ended),
            "{step:?}"
        );
        let term = self.a.term().unwrap();
        assert_eq!((term.cols(), term.rows()), self.size);
        let options = formatter::Options {
            trim: true,
            ..Default::default()
        };
        assert_eq!(
            formatter::format(term, options).unwrap(),
            self.text.as_bytes(),
            "{step:?}"
        );
    }
}

#[tokio::test]
async fn native_attachment_applies_the_valid_prefix() {
    let server = start(fast_limits());
    let mut c = Client::connect(&server).await;
    let welcome = c.hello().await;
    let session = c.create(json!({"argv": ["/bin/cat"]})).await;
    c.open(1, json!({"session": session.id})).await;
    let mut boot = c.bootstrap(1).await;
    for case in rule().examples {
        let mut viewers = HashMap::new();
        for (index, step) in case.batches.iter().flatten().enumerate() {
            let key = (step.connection, step.channel);
            if step.event["kind"] == "open" {
                let bootstrap = step.event["mode"] == "bootstrap";
                boot.attached.session.id = format!("{}-{index}", case.name);
                let a = open(&welcome, &boot, step.channel, bootstrap);
                let size = (boot.attached.cols, boot.attached.rows);
                viewers.insert(
                    key,
                    Viewer {
                        a,
                        text: String::new(),
                        size,
                        marker: 0,
                        bootstrap,
                        held: None,
                    },
                );
            } else {
                let invalid = case.first_bad == Some(index)
                    || (step.event["kind"] == "snapshot_end"
                        && case.first_bad.is_some_and(|bad| bad < index));
                viewers
                    .get_mut(&key)
                    .unwrap()
                    .receive(step, &boot.rest, invalid);
            }
        }
    }
}

fn observed(connection: u32, event: Value) -> Step {
    Step {
        connection,
        channel: 1,
        event,
    }
}

#[tokio::test]
async fn reconnect_to_an_exited_session() {
    let rule = rule();
    let server = start(fast_limits());
    let mut events = client(&server).await;
    events.ok("subscribe", json!({})).await;
    for padding in [0, 65536] {
        let gate = server.dir.path().join(format!("release-{padding}"));
        let script =
            r#"while ! test -f "$1"; do sleep .01; done; printf '%*shello' "$2" ''; exit 7"#;
        let session = events
            .create(json!({
                "argv": ["/bin/sh", "-c", script, "sh", gate, padding.to_string()],
                "on_exit": "keep"
            }))
            .await;
        let mut c = Client::connect(&server).await;
        let welcome = c.hello().await;
        c.open(1, json!({"session":session.id})).await;
        let boot = c.bootstrap(1).await;
        let cursor = open(&welcome, &boot, 1, false).resume().unwrap();
        assert_eq!((cursor.offset, cursor.marker), (0, 0));
        drop(c);
        events.wait_attachments(&session.id, 0).await;
        std::fs::write(gate, []).unwrap();
        let ended = events.wait_exit(&session.id).await;
        assert_eq!(ended.exit, Some(Exit::Code { code: 7 }));

        for requested in ["ended", "resume"] {
            let mut request = json!({"session": session.id});
            if requested == "resume" {
                request["resume"] = json!(cursor);
            } else if padding > 0 {
                continue;
            }
            let case = rule
                .reconnect
                .iter()
                .find(|case| case.batches[1][0].event["mode"] == requested)
                .unwrap_or_else(|| panic!("missing {requested} example"));
            let mut c = client(&server).await;
            c.open(1, request).await;
            let attached = c.attached(1).await;
            assert_eq!(attached.session.status, Status::Exited);
            assert_eq!(attached.session.exit, ended.exit);
            let mode = if attached.snapshot_bytes.is_some() {
                "ended"
            } else {
                "resume"
            };
            let mut replay = vec![observed(2, json!({"kind":"open","mode":mode}))];
            if mode == "resume" {
                assert_eq!((attached.offset, attached.marker), (0, 0));
                replay_to_close(&mut c, &mut replay).await;
            } else {
                assert_eq!((attached.offset, attached.marker), (5, 1));
                let boot = c.ready_after(1, attached).await;
                let boot = c.bootstrap_rest(1, boot).await;
                assert_eq!(boot.stream, []);
                assert_eq!(boot.text(), "hello");
                c.send(FrameType::Close, 1, &[]).await;
                assert_eq!(c.expect_closed(1).await, ClosedReason::Closed);
            }
            let initial = vec![
                observed(1, json!({"kind":"open"})),
                observed(1, json!({"kind":"disconnect"})),
            ];
            let mut trace = [initial, replay];
            assert_eq!(first_bad(&rule, &trace), case.first_bad, "{}", case.name);
            if mode == "resume" {
                let batch = &mut trace[1];
                let outputs = batch[1..]
                    .iter()
                    .take_while(|s| s.event["kind"] == "output")
                    .count();
                assert!(outputs > 0 && (padding == 0 || outputs > 1));
                let text: String = batch[1..=outputs]
                    .iter()
                    .map(|s| s.event["text"].as_str().unwrap())
                    .collect();
                assert_eq!(text, " ".repeat(padding) + "hello");
                batch[1].event["text"] = json!(&text[padding..]);
                batch.drain(2..=outputs);
            }
            assert_eq!(trace.as_slice(), case.batches, "{}", case.name);
        }
    }
}

async fn replay_to_close(c: &mut Client, replay: &mut Vec<Step>) {
    let mut offset = 0;
    loop {
        let (header, payload) = c.recv_on(1).await;
        let event = match header.frame_type {
            FrameType::Output => {
                let (start, bytes) = parse_output(&payload).unwrap();
                assert_eq!(start, offset);
                offset += bytes.len() as u64;
                json!({"kind":"output","text":std::str::from_utf8(bytes).unwrap()})
            }
            FrameType::Resized => {
                let size: Resized = serde_json::from_slice(&payload).unwrap();
                json!({"kind":"resized","cols":size.cols,"rows":size.rows})
            }
            FrameType::Exited => {
                let exit: Exited = serde_json::from_slice(&payload).unwrap();
                assert_eq!((exit.offset, exit.seq), (offset, 1));
                c.send(FrameType::Close, 1, &[]).await;
                let Exit::Code { code } = exit.exit else {
                    panic!("expected exit code")
                };
                json!({"kind":"exited","code":code})
            }
            FrameType::Closed => {
                let closed: Closed = serde_json::from_slice(&payload).unwrap();
                assert_eq!(closed.reason, ClosedReason::Closed);
                break;
            }
            other => panic!("unexpected {other:?}"),
        };
        replay.push(observed(2, event));
    }
}
